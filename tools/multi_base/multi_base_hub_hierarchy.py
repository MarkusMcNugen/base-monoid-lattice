"""A two-level hub partition: alpha hubs first, then beta hubs.

Partitions by value sets of alpha and then of beta keep every block a
product. The rule files cycles through an on-cycle alpha hub under
(alpha, gamma), then cycles through an on-cycle beta hub under (beta, delta),
and the rest under (alpha, gamma). Two instances: one where an alpha hub
and a gamma hub join M heavy betas to M deltas (a beta-only partition goes
quadratic), and the padded cross instance (the per-alpha-range program goes
quadratic).
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import as_map, dilworth_width, slope  # noqa: E402
from multi_base_factorized import (  # noqa: E402
    adaptive_size, block_size, enumerate_cycles, groupings)
from multi_base_hub_padding import padded_cross  # noqa: E402


def alpha_gamma_hub_instance(m, c):
    r1, r2, r3, r0 = set(), set(), set(), set()
    gamma_hub = m * c
    for i in range(m):
        r1.add((0, i))
        r2.add((i, gamma_hub))
        r3.add((gamma_hub, m + i))
        r0.add((m + i, 0))
        for t in range(c):
            r1.add((1 + i * c + t, i))
            r2.add((i, i * c + t))
            r3.add((i * c + t, i))
            r0.add((i, 1 + i * c + t))
    return r1, r2, r3, r0


def heavy(counts_a, counts_b):
    return {v for v in counts_a if counts_a[v] * counts_b[v] > 4 * (counts_a[v] + counts_b[v])}


def on_cycle_hubs(cycles, x, y, z):
    """Values of position x whose on-cycle degrees toward y and z are both
    large."""
    da = collections.Counter(p[0] for p in {(c[x], c[y]) for c in cycles})
    db = collections.Counter(p[0] for p in {(c[x], c[z]) for c in cycles})
    return heavy(da, db)


def two_level(cycles):
    alpha_hubs = on_cycle_hubs(cycles, 0, 1, 3)
    first = {c for c in cycles if c[0] in alpha_hubs}
    rest = cycles - first
    beta_hubs = on_cycle_hubs(rest, 1, 0, 2)
    second = {c for c in rest if c[1] in beta_hubs}
    third = rest - second
    ag1, _ = groupings(first)
    _, bd2 = groupings(second)
    ag3, _ = groupings(third)
    return block_size(ag1) + block_size(bd2) + block_size(ag3)


def big_blocks_first(cycles, c=4):
    """Whole (alpha, gamma) blocks whose product outweighs their sides go
    first; then whole (beta, delta) blocks among the rest; the leftover
    cycles are stored flat, four values each."""
    ag, _ = groupings(cycles)
    size, taken = 0, set()
    for (a, g), (bs, ds) in ag.items():
        if len(bs) * len(ds) >= c * (len(bs) + len(ds)):
            size += 2 + len(bs) + len(ds)
            taken |= {(a, b, g, d) for b in bs for d in ds}
    rest = cycles - taken
    _, bd = groupings(rest)
    for (b, d), (as_, gs) in bd.items():
        cells = {(a, b, g, d) for a in as_ for g in gs}
        if len(as_) * len(gs) >= c * (len(as_) + len(gs)) and cells <= rest:
            size += 2 + len(as_) + len(gs)
            rest = rest - cells
    return size + 4 * len(rest)


def overlap_instance(big_l, k):
    """An (alpha0, gamma0) block B x D, and a diagonal of (beta_i, delta_i)
    blocks that each hold the cell (alpha0, gamma0) plus k private alphas
    and gammas: the two kinds of big block overlap in one cell each."""
    r1, r2, r3, r0 = set(), set(), set(), set()
    a0, g0 = 0, 0
    for i in range(big_l):
        b, d = i, i
        r1.add((a0, b))
        r2.add((b, g0))
        r3.add((g0, d))
        r0.add((d, a0))
        for t in range(k):
            a = 1 + i * k + t
            g = 1 + i * k + t
            r1.add((a, b))
            r0.add((d, a))
            r2.add((b, g))
            r3.add((g, d))
    return r1, r2, r3, r0


def big_blocks_subtract(cycles, c=4):
    """As big_blocks_first, but a (beta, delta) block whose taken cycles form
    a sub-rectangle A1 x G1 is kept as two products,
    (A minus A1) x G and A1 x (G minus G1)."""
    ag, _ = groupings(cycles)
    size, taken = 0, set()
    for (a, g), (bs, ds) in ag.items():
        if len(bs) * len(ds) >= c * (len(bs) + len(ds)):
            size += 2 + len(bs) + len(ds)
            taken |= {(a, b, g, d) for b in bs for d in ds}
    _, bd = groupings(cycles)
    rest = cycles - taken
    for (b, d), (as_, gs) in bd.items():
        if len(as_) * len(gs) < c * (len(as_) + len(gs)):
            continue
        cells = {(a, b, g, d) for a in as_ for g in gs}
        gone = cells & taken
        if not cells & rest:
            continue
        a1 = {x[0] for x in gone}
        g1 = {x[2] for x in gone}
        if gone == {(a, b, g, d) for a in a1 for g in g1} and cells - gone <= rest:
            size += (2 + len(as_ - a1) + len(gs)) + (2 + len(a1) + len(gs - g1))
            rest = rest - cells
    return size + 4 * len(rest)


def beta_only(cycles):
    hubs = on_cycle_hubs(cycles, 1, 0, 2)
    ag, _ = groupings({c for c in cycles if c[1] not in hubs})
    _, bd = groupings({c for c in cycles if c[1] in hubs})
    return block_size(ag) + block_size(bd)


def measure(label, builds):
    rows = collections.defaultdict(list)
    for args, rels in builds:
        r1, r2, r3, r0 = rels
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        r0a = collections.defaultdict(set)
        for d, a in r0:
            r0a[a].add(d)
        cycles = enumerate_cycles(r0a, as_map(r1), as_map(r2), as_map(r3))
        ag, bd = groupings(cycles)
        sizes = {'alpha-range DP': adaptive_size(ag, bd), 'beta-only hubs': beta_only(cycles),
                 'two-level hubs': two_level(cycles), 'big blocks first': big_blocks_first(cycles),
                 'with subtraction': big_blocks_subtract(cycles)}
        rows['N'].append(n)
        for k, v in sizes.items():
            rows[k].append(v)
        print(f'  {label} {args} N {n:>6} w {w} cycles {len(cycles):>7} '
              + ' '.join(f'{k} {v:>7}' for k, v in sizes.items()))
    for k in ('alpha-range DP', 'beta-only hubs', 'two-level hubs', 'big blocks first',
              'with subtraction'):
        print(f'  {label} slope against N, {k}: {slope(rows["N"], rows[k]):.2f}')


def main():
    print('Two-level hub partition against the two rules each instance defeats.')
    measure('alpha-gamma hub', [((m, 16), alpha_gamma_hub_instance(m, 16)) for m in (32, 64, 128)])
    measure('padded cross', [((s,), padded_cross(s * s, s, 16)) for s in (4, 8, 16)])
    measure('plain cross', [((s,), padded_cross(s * s, s, 0)) for s in (4, 8, 16)])
    measure('overlap', [((big_l, 16), overlap_instance(big_l, 16)) for big_l in (32, 64, 128)])


if __name__ == '__main__':
    main()
