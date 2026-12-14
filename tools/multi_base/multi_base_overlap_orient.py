"""Three ways to settle a cycle that lies in a big block of each grouping,
measured against N * w: the full rule (the (beta, delta) block gives up a
rectangle of shared cells, else its free cells fall to stage 3), release
(the (alpha, gamma) blocks give up a non-rectangle), and orient (each shared
cell leaves the block whose short side is shorter). The width-2 instances
are a (beta, delta) block meeting big (alpha, gamma) blocks on its diagonal,
and a big (alpha, gamma) block meeting a diagonal of (beta, delta) blocks
that each meet one private big (alpha, gamma) block.
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import as_map, band, dilworth_width, slope  # noqa: E402
from multi_base_factorized import enumerate_cycles, groupings  # noqa: E402
from multi_base_full_rule import full_rule  # noqa: E402
from multi_base_hub_padding import padded_cross  # noqa: E402
from multi_base_hub_hierarchy import alpha_gamma_hub_instance, overlap_instance  # noqa: E402
from multi_base_square_proof import ordered_rels  # noqa: E402

TOTAL = 15
DONE = [0]

def diagonal_instance(k, q):
    """Beta 0 and delta 0 join all k alphas to all k gammas; each diagonal
    pair (i, i) also has q private betas and q private deltas."""
    r1, r2, r3, r0 = set(), set(), set(), set()
    for i in range(k):
        r1.add((i, 0))
        r2.add((0, i))
        r3.add((i, 0))
        r0.add((0, i))
        for t in range(q):
            x = 1 + i * q + t
            r1.add((i, x))
            r2.add((x, i))
            r3.add((i, x))
            r0.add((x, i))
    return r1, r2, r3, r0


def central_instance(h, q):
    """Alpha 0 and gamma 0 join h betas to h deltas. Beta j and delta j share
    q private alphas and gammas plus alpha_j and gamma_j, and the pair
    (alpha_j, gamma_j) has q private betas and deltas of its own."""
    r1, r2, r3, r0 = set(), set(), set(), set()
    step = q + 2
    for j in range(h):
        base = 1 + j * step
        b = d = base
        aj = gj = base + q
        r1.add((0, b))
        r2.add((b, 0))
        r3.add((0, d))
        r0.add((d, 0))
        for t in range(q):
            p = base + t
            r1.add((p, b))
            r0.add((d, p))
            r2.add((b, p))
            r3.add((p, d))
        r1.add((aj, b))
        r0.add((d, aj))
        r2.add((b, gj))
        r3.add((gj, d))
        for t in range(q):
            x = base + 1 + t
            r1.add((aj, x))
            r2.add((x, gj))
            r3.add((gj, x))
            r0.add((x, aj))
    return r1, r2, r3, r0


def product(xs, ys):
    return 2 + len(xs) + len(ys) if xs and ys else 0


def holed(xs, ys, holes):
    """Size of the product xs x ys less the cells in holes, a set of (x, y).
    A rectangle of holes leaves two products. Otherwise the rows without a
    hole form one product and each holed row is its own product, cut along
    whichever side gives the cheaper result."""
    if not holes:
        return product(xs, ys)
    hx = {x for x, _y in holes}
    hy = {y for _x, y in holes}
    if len(holes) == len(hx) * len(hy):
        return product(xs - hx, ys) + product(hx, ys - hy)

    def rows(xs, ys, holes):
        lost = collections.defaultdict(set)
        for x, y in holes:
            lost[x].add(y)
        return (product(xs - set(lost), ys)
                + sum(product({x}, ys - v) for x, v in lost.items()))
    return min(rows(xs, ys, holes), rows(ys, xs, {(y, x) for x, y in holes}))


def stage3(rest):
    """The cycles in no big block, grouped by (alpha, gamma); a group that is
    not a product is kept row by row, one row per beta."""
    left = collections.defaultdict(set)
    for a, b, g, d in rest:
        left[(a, g)].add((b, d))
    size = 0
    for cells in left.values():
        bs = {b for b, _d in cells}
        ds = {d for _b, d in cells}
        if len(cells) == len(bs) * len(ds):
            size += 2 + len(bs) + len(ds)
        else:
            rows = collections.defaultdict(set)
            for b, d in cells:
                rows[b].add(d)
            size += 2 + sum(1 + len(v) for v in rows.values())
    return size


def shared_rule(cycles, c, mode):
    """Every big block of both groupings, each shared cell given up by one
    of its two blocks as mode decides, then stage 3. Returns the size and
    the number of cycles the pieces represent."""
    ag, bd = groupings(cycles)
    big_ag = {k for k, (bs, ds) in ag.items() if len(bs) >= c and len(ds) >= c}
    big_bd = {k for k, (as_, gs) in bd.items() if len(as_) >= c and len(gs) >= c}
    holes_ag = collections.defaultdict(set)
    holes_bd = collections.defaultdict(set)
    for (b, d) in big_bd:
        as_, gs = bd[(b, d)]
        shared = {(a, g) for a in as_ for g in gs if (a, g) in big_ag}
        if mode == 'orient':
            short_bd = min(len(as_), len(gs))
            for a, g in shared:
                bs, ds = ag[(a, g)]
                if min(len(bs), len(ds)) <= short_bd:
                    holes_ag[(a, g)].add((b, d))
                else:
                    holes_bd[(b, d)].add((a, g))
            continue
        sa = {a for a, _g in shared}
        sg = {g for _a, g in shared}
        if len(shared) == len(sa) * len(sg):
            holes_bd[(b, d)] = shared
        else:
            for a, g in shared:
                holes_ag[(a, g)].add((b, d))
    size, kept = 0, 0
    rest = set(cycles)
    for (a, g) in big_ag:
        bs, ds = ag[(a, g)]
        size += holed(bs, ds, holes_ag[(a, g)])
        kept += len(bs) * len(ds) - len(holes_ag[(a, g)])
        rest -= {(a, b, g, d) for b in bs for d in ds}
    for (b, d) in big_bd:
        as_, gs = bd[(b, d)]
        size += holed(as_, gs, holes_bd[(b, d)])
        kept += len(as_) * len(gs) - len(holes_bd[(b, d)])
        rest -= {(a, b, g, d) for a in as_ for g in gs}
    return size + stage3(rest), kept + len(rest)


def run(label, rels):
    r1, r2, r3, r0 = rels
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    r0a = collections.defaultdict(set)
    for d, a in r0:
        r0a[a].add(d)
    cycles = enumerate_cycles(r0a, as_map(r1), as_map(r2), as_map(r3))
    c = 4 * w
    sizes = {'full rule': full_rule(cycles, c)}
    for mode in ('release', 'orient'):
        size, kept = shared_rule(cycles, c, mode)
        if kept != len(cycles):
            raise AssertionError(f'{label} {mode}: pieces hold {kept} of {len(cycles)} cycles')
        sizes[mode] = size
    DONE[0] += 1
    print(f'[{DONE[0]}/{TOTAL} done] {label:<22} N {n:>6} w {w} cycles {len(cycles):>8} | '
          + ' '.join(f'{k} {v / (n * w):6.3f}' for k, v in sizes.items()))
    return n, sizes


def sweep(label, builds):
    rows = collections.defaultdict(list)
    for arg, rels in builds:
        n, sizes = run(f'{label} {arg}', rels)
        rows['N'].append(n)
        for k, v in sizes.items():
            rows[k].append(v)
    print(f'{label:<22} slope of size against N: '
          + ' '.join(f'{k} {slope(rows["N"], rows[k]):.2f}' for k in sizes))


def main():
    print('size / (N * w) with c = 4w, for three ways to settle shared cells')
    run('band m=2048 w=4', [band(2048, 4) for _ in range(4)])
    run('band m=1024 w=8', [band(1024, 8) for _ in range(4)])
    run('ordered runs', ordered_rels(131072, 'the two opposite pairs alternate'))
    run('cross s=16', padded_cross(256, 16, 0))
    run('alpha-gamma hub', alpha_gamma_hub_instance(128, 16))
    run('overlap', overlap_instance(128, 16))
    sweep('diagonal q=16 k=', [(k, diagonal_instance(k, 16)) for k in (64, 128, 256)])
    sweep('central q=8 h=', [(h, central_instance(h, 8)) for h in (64, 128, 256)])
    sweep('central h=16 q=', [(q, central_instance(16, q)) for q in (8, 16, 32)])


if __name__ == '__main__':
    main()
