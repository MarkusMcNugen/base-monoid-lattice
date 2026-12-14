"""The full three-stage rule, measured against N * w.

Stage 1 takes whole (alpha, gamma) blocks with both sides >= c = 4w; stage 2
takes (beta, delta) blocks among the rest, a taken sub-rectangle leaving two
products; stage 3 groups the leftovers by (alpha, gamma). A leftover group
that is not a product is kept row by row, one row per beta, so every size
counted is a real representation.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import as_map, band, dilworth_width, uniform_random  # noqa: E402
from multi_base_factorized import enumerate_cycles, groupings  # noqa: E402
from multi_base_hub_padding import padded_cross  # noqa: E402
from multi_base_hub_hierarchy import alpha_gamma_hub_instance, overlap_instance  # noqa: E402
from multi_base_square_proof import ordered_rels  # noqa: E402


def full_rule(cycles, c):
    ag, bd = groupings(cycles)
    size, taken = 0, set()
    for (a, g), (bs, ds) in ag.items():
        if len(bs) >= c and len(ds) >= c:
            size += 2 + len(bs) + len(ds)
            taken |= {(a, b, g, d) for b in bs for d in ds}
    rest = cycles - taken
    for (b, d), (as_, gs) in bd.items():
        if len(as_) < c or len(gs) < c:
            continue
        cells = {(a, b, g, d) for a in as_ for g in gs}
        gone = cells & taken
        if not cells & rest:
            continue
        a1 = {x[0] for x in gone}
        g1 = {x[2] for x in gone}
        if gone == {(a, b, g, d) for a in a1 for g in g1} and cells - gone <= rest:
            size += (2 + len(as_ - a1) + len(gs)) + (2 + len(a1) + len(gs - g1))
            rest -= cells
    left = collections.defaultdict(set)
    for cyc in rest:
        left[(cyc[0], cyc[2])].add((cyc[1], cyc[3]))
    for _key, cells in left.items():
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


def main():
    cases = [('band m=2048 w=4', [band(2048, 4) for _ in range(4)]),
             ('band m=2048 w=8', [band(2048, 8) for _ in range(4)]),
             ('uniform m=362', [uniform_random(random.Random(7), 362, 32768) for _ in range(4)]),
             ('ordered runs', ordered_rels(131072, 'the two opposite pairs alternate')),
             ('cross s=16', padded_cross(256, 16, 0)),
             ('alpha-gamma hub', alpha_gamma_hub_instance(128, 16)),
             ('overlap', overlap_instance(128, 16))]
    for label, rels in cases:
        r1, r2, r3, r0 = rels
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        r0a = collections.defaultdict(set)
        for d, a in r0:
            r0a[a].add(d)
        cycles = enumerate_cycles(r0a, as_map(r1), as_map(r2), as_map(r3))
        size = full_rule(cycles, 4 * w)
        print(f'{label:<16} N {n:>6} w {w:>3} cycles {len(cycles):>8} size {size:>7} size/(N*w) {size / (n * w):.3f}')


if __name__ == '__main__':
    main()
