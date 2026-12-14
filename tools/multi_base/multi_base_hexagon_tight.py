"""Hexagon families for the fat-thin order's heavy backward predecessors,
the values in v's backward two-step frontier that receive more than w of
v's meeting values. In the spike family (width 1) one alpha's fat run
reaches d hubs whose runs of d values close through d backward hubs, and
private hexagons raise that alpha's degree. In the tight family M = w^3
alphas share w^2 forward hubs, each feeding a block of L = 2 w^3 values
that feeds the w backward hubs of its block, and every backward hub closes
through one value back to every alpha, so each alpha lists w^2 L meeting
values with w backward meeting edges apiece. Cycles held are checked
against closed walks.
"""
import collections
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width  # noqa: E402
from multi_base_hexagon_fan import fan_instance  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value  # noqa: E402
from multi_base_hexagon_grid import grid_instance  # noqa: E402
from multi_base_hexagon_hybrid import hybrid_value  # noqa: E402
from multi_base_k_cycle import hexagon_hub_instance  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402

OFF = 10 ** 9


def spike_instance(d, private):
    """Width 1. Alpha 0 has the fat run {0, 1}; value 0 feeds hubs j < d,
    hub j feeds the run j d .. j d + d - 1, which closes at backward hub j;
    every backward hub feeds value 0, which feeds alpha 0. Each private
    hexagon adds one tuple to every relation."""
    rels = [set() for _ in range(6)]
    rels[0].update({(0, 0), (0, 1)})
    rels[5].add((0, 0))
    for j in range(d):
        rels[1].add((0, j))
        rels[4].add((j, 0))
        for s in range(d):
            rels[2].add((j, j * d + s))
            rels[3].add((j * d + s, j))
    for t in range(private):
        rels[0].add((0, 2 + t))
        rels[1].add((2 + t, OFF + t))
        for i in (2, 3, 4):
            rels[i].add((OFF + t, OFF + t))
        rels[5].add((OFF + t, 0))
    return rels


def tight_instance(w, alphas=None, run=None, private=None):
    """M alphas (default w^3), each with a two-value fat run in each of w
    chains whose first value feeds the w forward hubs of that chain; forward
    hub h feeds the block h L .. h L + L - 1 (L defaults to 2 w^3); every
    value of block h feeds the backward hubs h w .. h w + w - 1; every
    backward hub feeds x5 = 0, which feeds every alpha. Private hexagons
    lift the alphas above every hub, unless their number per alpha is
    given."""
    m = w ** 3 if alphas is None else alphas
    run = 2 * w ** 3 if run is None else run
    if private is None:
        hub_degree = max(m + run, w ** 3 + m)
        private = (hub_degree - 2 * w) // 2 + 2
    rels = [set() for _ in range(6)]
    for v in range(m):
        for c in range(w):
            x1 = (c * m + v) * 2
            rels[0].update({(v, x1), (v, x1 + 1)})
            for c2 in range(w):
                rels[1].add((x1, c * w + c2))
        rels[5].add((0, v))
        for t in range(private):
            y = OFF + v * private + t
            rels[0].add((v, y))
            for i in range(1, 5):
                rels[i].add((y, y))
            rels[5].add((y, v))
    for h in range(w * w):
        for t in range(run):
            z = h * run + t
            rels[2].add((h, z))
            for c3 in range(w):
                rels[3].add((z, h * w + c3))
        for c3 in range(w):
            rels[4].add((h * w + c3, 0))
    return rels


def part_sharing():
    """How many values list each R3 tuple as a thin-start backward meeting
    edge: the thin-start edges are the sum of these counts over R3, so they
    are O(w^2 N) exactly when the counts average O(w^2) per tuple of N."""
    rng = random.Random(113)
    cases = [('tight w=2', lambda: tight_instance(2)), ('tight w=3', lambda: tight_instance(3)),
             ('tight w=4', lambda: tight_instance(4)), ('short w=2', lambda: short_instance(2)),
             ('short w=4', lambda: short_instance(4)), ('short w=6', lambda: short_instance(6)),
             ('hub d=32', lambda: hexagon_hub_instance(32))]
    for w in (2, 3, 4, 5):
        cases.append((f'band w={w}', lambda w=w: [band(512, w) for _ in range(6)]))
        cases.append((f'chains w={w}', lambda w=w: [chain_union(rng, 512, w) for _ in range(6)]))
    print('Values listing each R3 tuple as a thin-start backward meeting edge', flush=True)
    for step, (label, make) in enumerate(cases, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        stats, sharing = [], collections.Counter()
        _size, held = fat_thin_value(rels, stats, sharing)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        total = sum(sharing.values())
        if total != sum(s[6] for s in stats):
            raise AssertionError(f'{label}: sharing counts {total} differ from the thin-start edges')
        worst = max(sharing.values(), default=0)
        print(f'[{step}/{len(cases)} done] {label:<11} W {w} N {n:>7} | thin-start edges/(W^2 N) '
              f'{total / (w * w * n):6.3f} over {len(sharing)} tuples | per tuple: mean '
              f'{total / max(1, len(sharing)):7.2f} max {worst:6d} max/W^2 {worst / (w * w):6.2f}', flush=True)


def short_instance(w, groups=2):
    """The tight family with every degree at most s = 2w per side, so every
    run is shorter than 2w and every wedge is below 4w: per group, M = s
    alphas share w^2 forward hubs, each feeding a block of s values that
    feeds two backward hubs of its block; the w closers of the group take
    s backward hubs each and feed every alpha of the group. Private
    hexagons lift the alphas above every hub."""
    s, fan = 2 * w, 2
    m = s
    hub_degree = 2 * s
    private = (hub_degree - 3 * w) // 2 + 2
    rels = [set() for _ in range(6)]
    for g in range(groups):
        for a in range(m):
            v = g * m + a
            for c in range(w):
                x1 = ((g * w + c) * m + a) * 2
                rels[0].update({(v, x1), (v, x1 + 1)})
                for j in range(w):
                    rels[1].add((x1, (g * w + c) * w + j))
            for j in range(w):
                rels[5].add((g * w + j, v))
            for t in range(private):
                y = OFF + v * private + t
                rels[0].add((v, y))
                for i in range(1, 5):
                    rels[i].add((y, y))
                rels[5].add((y, v))
        for h in range(g * w * w, (g + 1) * w * w):
            for t in range(s):
                z = h * s + t
                rels[2].add((h, z))
                for u in range(fan):
                    rels[3].add((z, h * fan + u))
            for u in range(fan):
                bh = h * fan + u
                rels[4].add((bh, g * w + (bh - g * w * w * fan) // s))
    return rels


def part_short(ladder):
    print('Short family: every degree at most 2w per side, so the fat-thin phase takes the hubs',
          flush=True)
    for step, w_arg in enumerate(ladder, 1):
        rels = short_instance(w_arg)
        p = profile(rels)
        n, w, size, held, meet, thin = (p[k] for k in ('n', 'w', 'size', 'held', 'meet', 'from_thin'))
        parts = []
        two, two_held = hybrid_value(rels, 4 * w, parts)
        want = cycle_count(rels)
        if held != want or two_held != want:
            raise AssertionError(f'w={w_arg}: held {held} and {two_held} of {want}')
        (s1, h1), (s2, h2) = parts
        ww = w * w
        print(f'[{step}/{len(ladder)} done] w {w_arg} W {w} N {n:>7} hexagons {want:>9} | '
              f'two-phase size/(W^2 N) {two / (ww * n):6.3f} (wedge phase {h1} hexagons, '
              f'fat-thin phase {h2}) | fat-thin size/(W^2 N) {size / (ww * n):6.3f} '
              f'thin-start edges/(W^2 N) {thin / (ww * n):6.3f} meeting/(W^2 N) {meet / (ww * n):6.3f}',
              flush=True)


def profile(rels):
    """A dict of N, measured width w, fat-thin size, hexagons held, and
    sums over the processed values: meeting edges on the side the lemma
    does not bound (edges), meeting values of the fat forward piece (meet),
    heavy predecessors weighted by their value's degree (weighted), the
    meeting values the heavy predecessors receive (received), the fat
    forward piece's backward meeting edges from fat and from thin backward
    starts (from_fat, from_thin), and the meeting values thin starts reach
    (thin_meet)."""
    stats = []
    size, held = fat_thin_value(rels, stats)
    return {'n': sum(len(r) for r in rels), 'w': max(dilworth_width(r) for r in rels),
            'size': size, 'held': held, 'edges': sum(s[1] for s in stats),
            'meet': sum(s[4] for s in stats), 'weighted': sum(s[0] * s[2] for s in stats),
            'received': sum(s[3] for s in stats), 'from_fat': sum(s[5] for s in stats),
            'from_thin': sum(s[6] for s in stats), 'thin_meet': sum(s[7] for s in stats)}


def log_slope(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)


def part_spike(ladder):
    print('Spike family at width 1 with d^2 private hexagons: heavy predecessors weighted two ways',
          flush=True)
    ns, weights = [], []
    for step, d in enumerate(ladder, 1):
        rels = spike_instance(d, d * d)
        p = profile(rels)
        n, w, size, held, weighted, received = (p[k] for k in ('n', 'w', 'size', 'held', 'weighted', 'received'))
        if held != cycle_count(rels):
            raise AssertionError(f'd={d}: wrong hexagon count')
        ns.append(n)
        weights.append(weighted)
        print(f'[{step}/{len(ladder)} done] d {d:>3} w {w} N {n:>7} hexagons {held:>8} | '
              f'sum heavy*d(v)/(w^2 N) {weighted / (w * w * n):7.3f} '
              f'sum received/(w^2 N) {received / (w * w * n):6.3f} | fat-thin size/N {size / n:6.2f}',
              flush=True)
    print(f'  slope of sum heavy*d(v) against N: {log_slope(ns, weights):.2f}', flush=True)


def part_tight(ladder):
    print('Tight family: M = w^3 alphas, blocks of 2 w^3 values, fan-out w; W is the measured width',
          flush=True)
    ns, sizes, backs = [], [], []
    for step, w_arg in enumerate(ladder, 1):
        rels = tight_instance(w_arg)
        p = profile(rels)
        n, w, size, held, edges, meet, received = (p[k] for k in ('n', 'w', 'size', 'held', 'edges', 'meet',
                                                                  'received'))
        two, two_held = hybrid_value(rels, 4 * w)
        want = cycle_count(rels)
        if held != want or two_held != want:
            raise AssertionError(f'w={w_arg}: held {held} and {two_held} of {want}')
        ns.append(n)
        sizes.append(size)
        backs.append(edges)
        ww = w * w
        print(f'[{step}/{len(ladder)} done] w {w_arg} W {w} N {n:>7} hexagons {want:>10} | '
              f'fat-thin size/(W^2 N) {size / (ww * n):6.3f} size/(W^3 N) {size / (ww * w * n):6.3f} | '
              f'back edges/(W^2 N) {edges / (ww * n):6.3f} heavy received/(W^2 N) {received / (ww * n):6.3f} '
              f'meeting/(W^2 N) {meet / (ww * n):6.3f} | two-phase size/N {two / n:6.2f}', flush=True)
    print(f'  slopes against w: fat-thin size/N {log_slope(ladder, [s / n for s, n in zip(sizes, ns)]):.2f}, '
          f'back edges/N {log_slope(ladder, [e / n for e, n in zip(backs, ns)]):.2f}', flush=True)


def part_split():
    rng = random.Random(83)
    cases = [('tight w=2', lambda: tight_instance(2)), ('tight w=3', lambda: tight_instance(3)),
             ('tight w=4', lambda: tight_instance(4)), ('tight w=5', lambda: tight_instance(5)),
             ('grid w=2', lambda: grid_instance(2)), ('grid w=4', lambda: grid_instance(4)),
             ('grid w=6', lambda: grid_instance(6)), ('fan w=2', lambda: fan_instance(2)),
             ('fan w=4', lambda: fan_instance(4)), ('hub d=32', lambda: hexagon_hub_instance(32)),
             ('spike d=32', lambda: spike_instance(32, 1024)),
             ('band w=4', lambda: [band(512, 4) for _ in range(6)]),
             ('chains w=4', lambda: [chain_union(rng, 512, 4) for _ in range(6)])]
    print('Backward meeting edges of the fat forward piece, split by the backward start at v; '
          'the fat-start part is at most 4 W^2 N', flush=True)
    for step, (label, make) in enumerate(cases, 1):
        rels = make()
        p = profile(rels)
        n, w, held, from_fat, from_thin = (p[k] for k in ('n', 'w', 'held', 'from_fat', 'from_thin'))
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        if from_fat > 4 * w * w * n:
            raise AssertionError(f'{label}: fat-start meeting edges {from_fat} exceed 4 W^2 N')
        print(f'[{step}/{len(cases)} done] {label:<11} W {w} N {n:>7} | from fat starts/(W^2 N) '
              f'{from_fat / (w * w * n):6.3f} from thin starts/(W^2 N) {from_thin / (w * w * n):6.3f}',
              flush=True)


def part_reduce():
    """The thin-start backward meeting edges against the meeting values thin
    starts reach: by the width fact the edges at v are at most
    w (|thin meeting values| + |backward two-step frontier|)."""
    rng = random.Random(97)
    cases = [('tight w=2', lambda: tight_instance(2)), ('tight w=3', lambda: tight_instance(3)),
             ('tight w=4', lambda: tight_instance(4)), ('tight w=5', lambda: tight_instance(5)),
             ('short w=2', lambda: short_instance(2)), ('short w=4', lambda: short_instance(4)),
             ('short w=6', lambda: short_instance(6)), ('hub d=32', lambda: hexagon_hub_instance(32)),
             ('band w=2', lambda: [band(512, 2) for _ in range(6)]),
             ('band w=4', lambda: [band(512, 4) for _ in range(6)]),
             ('chains w=2', lambda: [chain_union(rng, 512, 2) for _ in range(6)]),
             ('chains w=4', lambda: [chain_union(rng, 512, 4) for _ in range(6)])]
    print('Thin-start backward meeting edges against the meeting values thin starts reach', flush=True)
    for step, (label, make) in enumerate(cases, 1):
        rels = make()
        p = profile(rels)
        n, w, held, from_thin, thin_meet = (p[k] for k in ('n', 'w', 'held', 'from_thin', 'thin_meet'))
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        print(f'[{step}/{len(cases)} done] {label:<11} W {w} N {n:>7} | thin meeting values/(W N) '
              f'{thin_meet / (w * n):6.3f} (/(W^2 N) {thin_meet / (w * w * n):6.3f}) | thin-start edges/(W^2 N) '
              f'{from_thin / (w * w * n):6.3f} edges per thin meeting value {from_thin / max(1, thin_meet):6.2f}',
              flush=True)


def main():
    if sys.argv[1:2] == ['split']:
        part_split()
    elif sys.argv[1:2] == ['short']:
        part_short(tuple(int(a) for a in sys.argv[2:]) or (2, 3, 4, 5, 6))
    elif sys.argv[1:2] == ['reduce']:
        part_reduce()
    elif sys.argv[1:2] == ['sharing']:
        part_sharing()
    elif sys.argv[1:2] == ['spike']:
        part_spike(tuple(int(a) for a in sys.argv[2:]) or (16, 32, 64, 128))
    elif sys.argv[1:2] == ['tight']:
        part_tight(tuple(int(a) for a in sys.argv[2:]) or (2, 3, 4, 5, 6))
    else:
        part_spike((16, 32, 64, 128))
        part_tight((2, 3, 4, 5, 6))


if __name__ == '__main__':
    main()
