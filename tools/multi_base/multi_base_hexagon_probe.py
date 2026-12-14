"""Testing the hexagon's w^2 law two ways. Part pay measures, for every value
the fat-thin order processes, its meeting edges E_v on the side the lemma
does not bound, against w^2 d(v): the open statement is that each value
pays w^2 per unit of its own degree. Part search hill-climbs over random
width-w instances (unions of w staircases with heavy-tailed runs, so hubs
arise on their own) to maximize the fat-thin size against w^2 N, then
regrows the best parameters at larger N to see whether the ratio rises.
"""
import collections
import json
import math
import os
import random
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width  # noqa: E402
from multi_base_hexagon_fan import fan_instance  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value, walk_from  # noqa: E402
from multi_base_hexagon_grid import grid_instance  # noqa: E402
from multi_base_hexagon_hybrid import hybrid_value  # noqa: E402
from multi_base_hexagon_joint import cases, joint_value, routed_value  # noqa: E402
from multi_base_hexagon_nested import combined_instance  # noqa: E402
from multi_base_hexagon_split import fanin_instance, thinthin_instance  # noqa: E402
from multi_base_hexagon_startkey import startkey_value  # noqa: E402
from multi_base_hexagon_tight import log_slope, short_instance, spike_instance, tight_instance  # noqa: E402
from multi_base_k_cycle import hexagon_hub_instance  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def payment(rels):
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    stats = []
    size, held = fat_thin_value(rels, stats)
    worst = max((e / (w * w * d) for d, e, *_rest in stats), default=0.0)
    total = sum(e for _d, e, *_rest in stats)
    return n, w, size, held, worst, total


def heavy_profile(rels):
    """The worst heavy-predecessor count per w^2, the heavy count weighted
    by degree against w^2 N, and the cycles held."""
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    stats = []
    _size, held = fat_thin_value(rels, stats)
    worst = max((h for _d, _e, h, *_rest in stats), default=0) / (w * w)
    weighted = sum(d * h for d, _e, h, *_rest in stats) / (w * w * n)
    return n, w, held, worst, weighted


def part_heavy():
    rng = random.Random(97)
    cases = [('hub d=32', hexagon_hub_instance(32)), ('combined d=32', combined_instance(32)),
             ('grid w=2', grid_instance(2)), ('grid w=4', grid_instance(4)), ('grid w=6', grid_instance(6)),
             ('fan w=2', fan_instance(2)), ('fan w=4', fan_instance(4)),
             ('band w=4', [band(512, 4) for _ in range(6)]),
             ('chains w=4', [chain_union(rng, 512, 4) for _ in range(6)])]
    print('Heavy backward predecessors per value under fat-thin', flush=True)
    for step, (label, rels) in enumerate(cases, 1):
        n, w, held, worst, weighted = heavy_profile(rels)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        print(f'[{step}/{len(cases)} done] {label:<14} w {w} N {n:>7} | max_v heavy/w^2 {worst:6.3f} '
              f'sum heavy*d/(w^2 N) {weighted:6.3f}', flush=True)


def heavy_sums(rels):
    """N, measured width, hexagons held, the heavy predecessors weighted by
    their value's degree, and the meeting values they receive."""
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    stats = []
    _size, held = fat_thin_value(rels, stats)
    weighted = sum(d * h for d, _e, h, *_rest in stats)
    received = sum(r for _d, _e, _h, r, *_rest in stats)
    return n, w, held, weighted, received


def part_wfamilies():
    """Structural families grown at fixed width: both heavy sums against
    W^2 N at each size, and their log-log slopes against N."""
    families = [('hub', lambda k: hexagon_hub_instance(16 * k)),
                ('grid w=3', lambda k: grid_instance(3, 2 * k)),
                ('fan w=3', lambda k: fan_instance(3, 2 * k)),
                ('spike', lambda k: spike_instance(16 * k, 256 * k * k)),
                ('tight w=3', lambda k: tight_instance(3, 27 * k, 54 * k))]
    ladder = (1, 2, 4)
    total, step = len(families) * len(ladder), 0
    print('Heavy sums of structural families grown at fixed width', flush=True)
    for label, make in families:
        ns, weights, recvs = [], [], []
        for k in ladder:
            rels = make(k)
            n, w, held, weighted, received = heavy_sums(rels)
            if held != cycle_count(rels):
                raise AssertionError(f'{label} k={k}: wrong hexagon count')
            step += 1
            ns.append(n)
            weights.append(weighted)
            recvs.append(received)
            print(f'[{step}/{total} done] {label:<10} k {k} W {w} N {n:>7} hexagons {held:>9} | '
                  f'sum heavy*d(v)/(W^2 N) {weighted / (w * w * n):7.3f} '
                  f'sum received/(W^2 N) {received / (w * w * n):6.3f}', flush=True)
        if min(weights) > 0 and min(recvs) > 0:
            print(f'  {label}: slopes against N, heavy*d(v) {log_slope(ns, weights):.2f}, '
                  f'received {log_slope(ns, recvs):.2f}', flush=True)


def weighted_growth(genome, m):
    """The least log-log slope against N, over sizes m, 2m and 4m, of the
    degree-weighted heavy sum and of the received sum, with the points;
    zeros when a size has no heavy predecessor."""
    pts = []
    for mm in (m, 2 * m, 4 * m):
        n, _w, _held, weighted, received = heavy_sums(build(genome, mm))
        if not weighted or not received:
            return 0.0, 0.0, pts
        pts.append((n, weighted, received))
    pairs = list(zip(pts, pts[1:]))
    grow = min(math.log(b[1] / a[1]) / math.log(b[0] / a[0]) for a, b in pairs)
    recv = min(math.log(b[2] / a[2]) / math.log(b[0] / a[0]) for a, b in pairs)
    return grow, recv, pts


def part_wslope(w, m, rounds):
    """Hill-climb over random width-w staircase unions on the growth of the
    degree-weighted heavy sum across three sizes, then regrow the best."""
    rng = random.Random(73 + w)
    genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
    best, recv, _pts = weighted_growth(genome, m)
    print(f'Weighted-sum growth search at width {w}, m = {m}..{4 * m}: start slope {best:.3f}', flush=True)
    for step in range(1, rounds + 1):
        trial = dict(genome)
        for _ in range(rng.choice((1, 1, 2, 3))):
            trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
        s, r, _pts = weighted_growth(trial, m)
        if s > best:
            best, recv, genome = s, r, trial
        print(f'[{step}/{rounds} rounds] trial slope {s:.3f} best {best:.3f} '
              f'(received slope at the best {recv:.3f})', flush=True)
    print('Best parameters regrown:', flush=True)
    for mm in (m, 2 * m, 4 * m, 8 * m):
        rels = build(genome, mm)
        n, wm, held, weighted, received = heavy_sums(rels)
        if held != cycle_count(rels):
            raise AssertionError(f'm={mm}: wrong hexagon count')
        print(f'  m {mm:>5} N {n:>7} W {wm} hexagons {held:>10} | sum heavy*d(v)/(W^2 N) '
              f'{weighted / (wm * wm * n):7.3f} sum received/(W^2 N) {received / (wm * wm * n):6.3f}',
              flush=True)


def two_phase_score(genome, m):
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    size, held = hybrid_value(rels, 4 * w)
    return (size / (w * w * n) if held else 0.0), n, w, held


def part_tsearch(m, rounds, widths):
    """At each width, hill-climb over random staircase unions on the
    two-phase size against W^2 N, then regrow the best at 2m and 4m with
    the phase split; the best found at each width shows how the value
    scales with w."""
    for w in widths:
        rng = random.Random(79 + w)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        best, n, wm, held = two_phase_score(genome, m)
        print(f'Two-phase search at width {w}, m = {m}: start {best:.3f} (N {n}, W {wm}, hexagons {held})',
              flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
            s, n, wm, held = two_phase_score(trial, m)
            if s > best:
                best, genome = s, trial
            print(f'[{step}/{rounds} rounds] w {w} trial {s:.3f} best two-phase size/(W^2 N) {best:.3f} '
                  f'(last N {n}, W {wm}, hexagons {held})', flush=True)
        print(f'Best at width {w}, regrown:', flush=True)
        for mm in (m, 2 * m, 4 * m):
            rels = build(genome, mm)
            n = sum(len(r) for r in rels)
            wm = max(dilworth_width(r) for r in rels)
            parts = []
            size, held = hybrid_value(rels, 4 * wm, parts)
            if held != cycle_count(rels):
                raise AssertionError(f'w={w} m={mm}: wrong hexagon count')
            (s1, h1), (s2, h2) = parts
            print(f'  m {mm:>5} N {n:>7} W {wm} hexagons {held:>10} | two-phase size/(W^2 N) '
                  f'{size / (wm * wm * n):6.3f} size/N {size / n:7.2f} | wedge phase {s1 / n:6.2f} N '
                  f'({h1} hexagons), fat-thin phase {s2 / n:6.2f} N ({h2} hexagons)', flush=True)


def sharing_score(genome, m):
    """The largest number of values listing one R3 tuple as a thin-start
    meeting edge, against W^2, and the thin-start edges against W^2 N."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    stats, sharing = [], collections.Counter()
    _size, held = fat_thin_value(rels, stats, sharing)
    if not held or not sharing:
        return 0.0, 0.0, n, w
    return max(sharing.values()) / (w * w), sum(sharing.values()) / (w * w * n), n, w


def short_gene(rng):
    return (rng.randrange(10 ** 9), rng.choice((0.0, 0.5, 1.0, 2.0, 3.0)), rng.choice((0.0, 0.05, 0.1)),
            rng.choice((0.01, 0.02, 0.03)))


def part_shunt(m, rounds, widths):
    """At each width, hill-climb over random staircase unions with short runs
    on the largest per-tuple sharing count against W^2, then regrow the best
    at 2m and 4m."""
    for w in widths:
        rng = random.Random(137 + w)
        genome = {(i, c): short_gene(rng) for i in range(6) for c in range(w)}
        best, edges, n, wm = sharing_score(genome, m)
        print(f'Sharing hunt at width {w}, m = {m}: start max/W^2 {best:.3f} (thin-start edges {edges:.3f} W^2 N)',
              flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = short_gene(rng)
            s, e, n, wm = sharing_score(trial, m)
            if s > best:
                best, edges, genome = s, e, trial
            print(f'[{step}/{rounds} rounds] w {w} trial max/W^2 {s:.3f} best {best:.3f} '
                  f'(thin-start edges at the best {edges:.3f} W^2 N, last N {n}, W {wm})', flush=True)
        print(f'Best at width {w}, regrown:', flush=True)
        for mm in (m, 2 * m, 4 * m):
            s, e, n, wm = sharing_score(genome, mm)
            print(f'  m {mm:>5} N {n:>7} W {wm} | max per-tuple count/W^2 {s:6.3f} thin-start edges/(W^2 N) {e:6.3f}',
                  flush=True)


def phase_cases(rng):
    cases = [('tight w=2', lambda: tight_instance(2)), ('tight w=3', lambda: tight_instance(3)),
             ('tight w=4', lambda: tight_instance(4)), ('short w=3', lambda: short_instance(3)),
             ('grid w=2', lambda: grid_instance(2)), ('grid w=4', lambda: grid_instance(4)),
             ('grid w=6', lambda: grid_instance(6)), ('fan w=2', lambda: fan_instance(2)),
             ('fan w=4', lambda: fan_instance(4)), ('hub d=32', lambda: hexagon_hub_instance(32)),
             ('combined d=32', lambda: combined_instance(32)), ('spike d=32', lambda: spike_instance(32, 1024))]
    for w in (2, 3, 4, 5, 6):
        cases.append((f'band w={w}', lambda w=w: [band(512, w) for _ in range(6)]))
        cases.append((f'chains w={w}', lambda w=w: [chain_union(rng, 512, w) for _ in range(6)]))
    return cases


def part_listings():
    """How many high wedges pay for each tuple in the wedge phase: the phase
    is O(W^2 N) when the tuples are paid for O(W^2) times each on average."""
    cases = phase_cases(random.Random(131))
    print('Wedge phase: high wedges paying for each tuple', flush=True)
    for step, (label, make) in enumerate(cases, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts, listings, third = [], collections.Counter(), collections.Counter()
        _size, held = hybrid_value(rels, 4 * w, parts, None, listings, third)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        (s1, _h1), _second = parts
        row = []
        for name, counts in (('steps 1-2', listings), ('step 3', third)):
            worst = max(counts.values(), default=0)
            row.append(f'{name}: {sum(counts.values()) / n:6.2f} per tuple of N, at most {worst:4d} on one '
                       f'({worst / (w * w):5.2f} W^2)')
        print(f'[{step}/{len(cases)} done] {label:<13} W {w} N {n:>7} | wedge phase {s1 / (w * w * n):6.3f} W^2N | '
              + ' | '.join(row), flush=True)


def part_phases():
    """The two-phase value split into its wedge and fat-thin phases, with
    each high wedge's product size against W times its local degree L: if
    every product is O(W L), the wedge phase is O(W^2 N), since the local
    degrees of all wedges sum to at most 2 W N."""
    cases = phase_cases(random.Random(109))
    print('Two-phase value by phase; high-wedge products against W L', flush=True)
    for step, (label, make) in enumerate(cases, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts, wedges = [], []
        size, held = hybrid_value(rels, 4 * w, parts, wedges)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        (s1, h1), (s2, h2) = parts
        ww = w * w * n
        worst = max((s / (w * loc) for loc, s in wedges), default=0.0)
        total_l = sum(loc for loc, _s in wedges)
        mean = s1 / (w * total_l) if total_l else 0.0
        print(f'[{step}/{len(cases)} done] {label:<13} W {w} N {n:>7} | wedge phase {s1 / ww:6.3f} W^2N '
              f'({h1} hexagons, {len(wedges)} wedges) fat-thin phase {s2 / ww:6.3f} W^2N ({h2}) | '
              f'product/(W L) mean {mean:6.3f} max {worst:7.3f}', flush=True)


def part_pay():
    rng = random.Random(61)
    cases = [('hub d=32', hexagon_hub_instance(32)), ('combined d=32', combined_instance(32)),
             ('grid w=2', grid_instance(2)), ('grid w=4', grid_instance(4)), ('grid w=6', grid_instance(6)),
             ('fan w=2', fan_instance(2)), ('fan w=4', fan_instance(4)),
             ('band w=2', [band(512, 2) for _ in range(6)]), ('band w=4', [band(512, 4) for _ in range(6)]),
             ('chains w=2', [chain_union(rng, 512, 2) for _ in range(6)]),
             ('chains w=4', [chain_union(rng, 512, 4) for _ in range(6)])]
    print('Per-value payment: meeting edges E_v against w^2 d(v)', flush=True)
    for step, (label, rels) in enumerate(cases, 1):
        n, w, size, held, worst, total = payment(rels)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        print(f'[{step}/{len(cases)} done] {label:<14} w {w} N {n:>7} | max_v E_v/(w^2 d(v)) {worst:6.3f} '
              f'sum E/(w^2 N) {total / (w * w * n):6.3f} | size/(w^2 N) {size / (w * w * n):6.3f}',
              flush=True)


def staircase(rng, m, mean_run, hub_p, hub_len):
    """A monotone chain over [0, m)^2: runs alternate vertical and
    horizontal, of length 1 + an exponential with mean mean_run - 1, and
    with probability hub_p of length hub_len."""
    pts = set()
    a, b = rng.randrange(m // 8 + 1), rng.randrange(m // 8 + 1)
    vertical = rng.random() < 0.5
    while a < m and b < m:
        if rng.random() < hub_p:
            length = hub_len
        else:
            length = 1 + int(rng.expovariate(1.0 / mean_run)) if mean_run > 0 else 1
        for _ in range(length):
            pts.add((a, b))
            if vertical:
                b += 1
            else:
                a += 1
            if a >= m or b >= m:
                break
        vertical = not vertical
    return pts


def build(genome, m):
    rels = [set() for _ in range(6)]
    for (i, _c), (seed, mean_run, hub_p, hub_frac) in genome.items():
        rng = random.Random(seed)
        rels[i] |= staircase(rng, m, mean_run, hub_p, max(2, int(hub_frac * m)))
    return rels


def random_gene(rng):
    return (rng.randrange(10 ** 9), rng.choice((0.0, 0.5, 1.0, 2.0)), rng.choice((0.0, 0.02, 0.05, 0.1)),
            rng.choice((0.02, 0.05, 0.1, 0.2)))


def score(genome, m):
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    size, held = fat_thin_value(rels)
    return (size / (w * w * n) if held else 0.0), n, w, held


def part_search(w, m, rounds, save=None):
    """Hill-climb on fat-thin against w^2 N at width w, then regrow the best
    genome at 2m to 8m. With save, writes the best genome there as JSON for
    wedgegrow."""
    rng = random.Random(67 + w)
    genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
    best, n, wm, held = score(genome, m)
    print(f'Search at width {w}, m = {m}: start score {best:.3f} (N {n}, w {wm}, hexagons {held})', flush=True)
    for step in range(1, rounds + 1):
        trial = dict(genome)
        for _ in range(rng.choice((1, 1, 2, 3))):
            trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
        s, n, wm, held = score(trial, m)
        if s > best:
            best, genome = s, trial
        if step % 10 == 0:
            print(f'[{step}/{rounds} rounds] best size/(w^2 N) {best:.3f} (last N {n}, w {wm}, hexagons {held})',
                  flush=True)
    if save:
        with open(save, 'w', encoding='utf-8') as out:
            json.dump([[i, c, *gene] for (i, c), gene in genome.items()], out)
    print('Regrowing the best parameters at larger N:', flush=True)
    for mm in (m, 2 * m, 4 * m, 8 * m):
        rels = build(genome, mm)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        size, held = fat_thin_value(rels)
        two_parts = []
        two, two_held = hybrid_value(rels, 4 * wm, two_parts)
        if held != cycle_count(rels) or two_held != held:
            raise AssertionError(f'm={mm}: counts disagree')
        ww = wm * wm * n
        print(f'  m {mm:>5} N {n:>7} w {wm} hexagons {held:>10} | fat-thin size/(w^2 N) {size / ww:6.3f} '
              f'two-phase {two / ww:6.3f} (wedge phase {two_parts[0][0] / ww:6.3f}, fat-thin phase '
              f'{two_parts[1][0] / ww:6.3f})', flush=True)


def growth(genome, m):
    """Slope of log size against log N between sizes m and 2m, with the
    hexagon counts at both."""
    pts = []
    for mm in (m, 2 * m):
        rels = build(genome, mm)
        n = sum(len(r) for r in rels)
        size, held = fat_thin_value(rels)
        if not held:
            return 0.0, 0, 0
        pts.append((n, size, held))
    (n1, s1, h1), (n2, s2, h2) = pts
    return math.log(s2 / s1) / math.log(n2 / n1), h1, h2


def part_slope(w, m, rounds):
    """Hill-climb on the growth slope itself: a slope that stays above 1
    as the instances grow is what a counterexample to linearity needs."""
    rng = random.Random(71 + w)
    genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
    best, h1, h2 = growth(genome, m)
    print(f'Slope search at width {w}, m = {m}..{2 * m}: start slope {best:.3f}', flush=True)
    for step in range(1, rounds + 1):
        trial = dict(genome)
        for _ in range(rng.choice((1, 1, 2, 3))):
            trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
        s, h1, h2 = growth(trial, m)
        if s > best and h1 > 100:
            best, genome = s, trial
        if step % 10 == 0:
            print(f'[{step}/{rounds} rounds] best slope {best:.3f} (last hexagons {h1} -> {h2})', flush=True)
    print('Best parameters at 4m and 8m:', flush=True)
    for mm in (m, 2 * m, 4 * m, 8 * m):
        rels = build(genome, mm)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        size, held = fat_thin_value(rels)
        print(f'  m {mm:>5} N {n:>7} w {wm} hexagons {held:>10} fat-thin size/N {size / n:7.3f}', flush=True)


def thin_start_classes(rels):
    """The fat-thin order's backward meeting edges at v, r(v, x4) summed
    over v's backward two-step values x4, split by the charge that bounds
    them: x4 behind a start fat at v (Lemma F), light (r at most W), heavy
    behind a tuple fat at x4, heavy behind a start thin at both ends, and
    the rest (thin at x4, behind a start fat at its own end). Returns the
    sums by class, N and W."""
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    chain_of = [{} for _ in range(6)]
    for i, rel in enumerate(rels):
        for c, chain in enumerate(chain_partition(rel)):
            for t in chain:
                chain_of[i][t] = c
    out_run = [collections.Counter() for _ in range(6)]
    in_run = [collections.Counter() for _ in range(6)]
    for i, rel in enumerate(rels):
        for t in rel:
            out_run[i][(t[0], chain_of[i][t])] += 1
            in_run[i][(t[1], chain_of[i][t])] += 1
    nxt = [collections.defaultdict(set) for _ in range(6)]
    prv = [collections.defaultdict(set) for _ in range(6)]
    for i, rel in enumerate(rels):
        for x, y in rel:
            nxt[i][x].add(y)
            prv[(i + 1) % 6][y].add(x)
    deg = {}
    for i in range(6):
        for x in set(nxt[i]) | set(prv[i]):
            deg[(i, x)] = len(nxt[i][x]) + len(prv[i][x])
    sums = collections.Counter()
    for v in sorted(deg, key=lambda key: -deg[key]):
        i, x = v
        back, back2 = (i - 1) % 6, (i - 2) % 6
        fwd_all, bwd_all = set(nxt[i].get(x, ())), set(prv[i].get(x, ()))
        fwd_fat = {y for y in fwd_all if out_run[i][(x, chain_of[i][(x, y)])] >= 2}
        bwd_fat = {u for u in bwd_all if in_run[back][(x, chain_of[back][(u, x)])] >= 2}
        if fwd_fat and bwd_all:
            meet = set(walk_from(nxt, i, fwd_fat, 1)[-1]) & set(walk_from(prv, i, bwd_all, -1)[-1])
            kinds = collections.defaultdict(set)
            for u in bwd_all:
                start_fat = out_run[back][(u, chain_of[back][(u, x)])] >= 2
                for x4 in prv[back][u]:
                    if u in bwd_fat:
                        kinds[x4].add('fat start')
                    elif out_run[back2][(x4, chain_of[back2][(x4, u)])] >= 2:
                        kinds[x4].add('fat at x4')
                    else:
                        kinds[x4].add('rest' if start_fat else 'thin-thin')
            for x4, found in kinds.items():
                r = len(meet & prv[back2][x4])
                if r:
                    order = ('fat start', 'light', 'fat at x4', 'thin-thin', 'rest')
                    sums[next(k for k in order if k in found or (k == 'light' and r <= w))] += r
        for y in fwd_fat:
            nxt[i][x].discard(y)
            prv[(i + 1) % 6][y].discard(x)
        for u in bwd_fat:
            prv[i][x].discard(u)
            nxt[back][u].discard(x)
    return sums, n, w


def part_classes():
    """Theorem M against the families: the fat-thin backward meeting edges
    by class, against W^2 N. Every class but the rest is O(w^2 N)."""
    rows = cases((2, 3, 4, 5))
    rows += [(f'thinthin w={w}', lambda w=w: thinthin_instance(w)) for w in (4, 5)]
    rows += [(f'fan-in fat k={k}', lambda k=k: fanin_instance(k, 8, fat=True)) for k in (64, 256)]
    rows += [(f'tight low w={w}', lambda w=w: tight_instance(w, private=4 * (w + 1))) for w in (3, 4, 5)]
    names = ('fat start', 'light', 'fat at x4', 'thin-thin', 'rest')
    print('Fat-thin backward meeting edges by class, against W^2 N', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        sums, n, w = thin_start_classes(make())
        ww = w * w * n
        cells = ' '.join(f'{name} {sums[name] / ww:6.3f}' for name in names)
        print(f'[{step}/{len(rows)} done] {label:<16} W {w} N {n:>7} | {cells}', flush=True)


def walker_instance(w, blocks=4):
    """Blocks of K = w^2 walkers, each with an in-run of R = 2 w^2 + 4 w and
    one out-tuple per chain b to its block's value y1(b), which has an
    out-run of R - K in each of w chains. One hexagon per walker and chain
    b closes through the first value of y1(b)'s first run, the block's z and
    x4, and the first value of the walker's in-run. Every walker wedge is
    the highest and walks all w (R - K) two-step states of its y1, one of
    them useful."""
    k, r = w * w, 2 * w * w + 4 * w
    rels = [set() for _ in range(6)]
    for j in range(blocks):
        for b in range(w):
            y1 = j * w + b
            for c in range(w):
                for t in range(r - k):
                    rels[1].add((y1, ((c * blocks + j) * w + b) * (r - k) + t))
            rels[2].add(((j * w + b) * (r - k), j))
        rels[3].add((j, j))
        for kk in range(k):
            x0 = j * k + kk
            for t in range(r):
                rels[5].add((x0 * r + t, x0))
            for b in range(w):
                rels[0].add((x0, j * w + b))
            rels[4].add((j, x0 * r))
    return rels


def closed_walker_instance(w, blocks=4):
    """walker_instance with every two-step state closed: each value y2 of
    y1(b)'s run in chain c goes to its own meeting value z(j, b, c), in y2's
    order, and every z of block j to the block's x4, which reaches the first
    value of each walker's in-run. Every walker wedge is still the highest
    (its local degree R + 1 tops y1's R, z's R - K + 1 and x4's w^2 + K),
    and all w (R - K) two-step states of its y1 are useful:
    blocks w^3 (w (R - K) + 1) with the one backward state per wedge.
    Dead-end sentinel tuples, w ahead of each block's walkers in R0 and w
    ahead of the first y1 in R1, in falling order, set one chain per
    column, so the cover keeps every walker in one chain per y1 and every
    y1's runs in one chain per c."""
    k, r = w * w, 2 * w * w + 4 * w
    rels = [set() for _ in range(6)]
    for c in range(w):
        rels[1].add((-1 - c, c * blocks * w * (r - k) - 0.5))
    for j in range(blocks):
        for b in range(w):
            rels[0].add((j * k - 1 + (w - b) / (w + 1), j * w + b))
            y1 = j * w + b
            for c in range(w):
                group = (c * blocks + j) * w + b
                for t in range(r - k):
                    rels[1].add((y1, group * (r - k) + t))
                    rels[2].add((group * (r - k) + t, group))
                rels[3].add((group, j))
        for kk in range(k):
            x0 = j * k + kk
            for t in range(r):
                rels[5].add((x0 * r + t, x0))
            for b in range(w):
                rels[0].add((x0, j * w + b))
            rels[4].add((j, x0 * r))
    return rels


def fan_walker_instance(w, k, r_u, r_z):
    """One block of k walkers sharing w values y1, as in
    closed_walker_instance, with each y1 having an out-run of r_u in each
    of w chains c, and every value y2 of those runs taking one meeting
    value in each of w chains c': chain c' gives each run of r_z
    consecutive y2 one meeting value, which goes to x4(c'), and each x4
    reaches the first value of every walker's in-run. The walkers'
    in-runs of k + r_u + 1 keep their wedges the highest when r_z >= w^2
    and r_z divides r_u. Each walker wedge then has w r_u useful states
    with w third steps each: k w^3 r_u forward third steps, and
    k w^4 r_u / r_z backward."""
    r = k + r_u + 1
    rels = [set() for _ in range(6)]
    for c in range(w):
        rels[1].add((-1 - c, c * w * r_u - 0.5))
    for b in range(w):
        rels[0].add((-1 + (w - b) / (w + 1), b))
        for c in range(w):
            group = c * w + b
            for t in range(r_u):
                y2 = group * r_u + t
                rels[1].add((b, y2))
                for cc in range(w):
                    rels[2].add((y2, cc * w * w * r_u // r_z + y2 // r_z))
    for cc in range(w):
        for z in range(w * w * r_u // r_z):
            rels[3].add((cc * w * w * r_u // r_z + z, cc))
    for i in range(k):
        for t in range(r):
            rels[5].add((i * r + t, i))
        for b in range(w):
            rels[0].add((i, b))
        for cc in range(w):
            rels[4].add((cc, i * r))
    return rels


def part_wfan(rows=((2, 16, 16, 4), (2, 64, 64, 4), (3, 81, 81, 9), (4, 64, 64, 16), (5, 125, 125, 25))):
    """The restated O1 on fan_walker_instance(w, k, r_u, r_z): the wedge
    phase's third steps against the count the construction makes,
    k w^3 r_u (1 + 1 / r_z), and against W^2 N, with the useful states
    against W N and the two-phase and fat-thin values and the route's
    cheapest against W^2 N."""
    print('Fanned walkers: third steps against their count, and the values', flush=True)
    for step, (w, k, r_u, r_z) in enumerate(rows, 1):
        rels = fan_walker_instance(w, k, r_u, r_z)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        detail = collections.Counter()
        two, held = hybrid_value(rels, 4 * wm, detail=detail)
        cheapest, routed_held, name, sizes = routed_value(rels)
        if not held == routed_held == cycle_count(rels):
            raise AssertionError(f'fanned walkers {w, k, r_u, r_z}: wrong hexagon count')
        count = k * w ** 3 * r_u + k * w ** 3 * r_u // r_z
        wn, ww = wm * n, wm * wm * n
        print(f'[{step}/{len(rows)} done] w {w} k {k} r_u {r_u} r_z {r_z} W {wm} N {n:>7} | third steps '
              f'{detail["third"]} against {count} ({detail["third"] / ww:6.3f} W^2N), useful '
              f'{detail["useful"] / wn:6.3f}, meeting {detail["meeting"] / wn:6.3f} W N | two-phase {two / ww:6.3f}, '
              f'shared states {sizes["two-phase shared states"] / ww:6.3f}, keyed backward '
              f'{sizes["two-phase keyed backward"] / ww:6.3f}, fat-thin {sizes["fat-thin"] / ww:6.3f}, '
              f'cheapest {name} {cheapest / ww:6.3f} W^2N', flush=True)


def part_union(w=3):
    """A disjoint union of R8's subset family, R9's cluster family and
    R11's fanned walkers at width w, each part's values shifted 10^12 apart: the
    route's single value against the route taken per connected component
    (component_routed_value), with each part's chosen value, against
    W^2 N."""
    from multi_base_hexagon_joint import component_routed_value
    from multi_base_hexagon_startkey import cluster_instance, subsets_instance
    pieces = {'subsets': subsets_instance(w), 'cluster': cluster_instance(w),
              'fanned': fan_walker_instance(w, w ** 3, w ** 3, w * w)}
    rels = [set().union(*({(x + p * 10 ** 12, y + p * 10 ** 12) for x, y in part[i]}
                          for p, part in enumerate(pieces.values(), 1))) for i in range(6)]
    n = sum(len(r) for r in rels)
    wm = max(dilworth_width(r) for r in rels)
    whole, held, name, sizes = routed_value(rels)
    split, split_held, chosen = component_routed_value(rels)
    if not held == split_held == cycle_count(rels):
        raise AssertionError('union: wrong hexagon count')
    ww = wm * wm * n
    print(f'union of subsets, cluster and fanned walkers at w = {w}: W {wm} N {n} | one value: {name} '
          f'{whole / ww:6.3f} W^2N | per component {split / ww:6.3f} W^2N: '
          + ', '.join(f'{nm} {s / ww:6.3f}' for s, nm in chosen), flush=True)


def merged_walker_instance(w, k, r_u):
    """fan_walker_instance with every y1 reaching the same meeting values:
    y1 b's w r_u values y2 (chain c, step t) go one to one onto meeting
    values s = c r_u + t, in chain b of R2, so each meeting value takes one
    y2 from every y1; meeting value s goes to x4(s // r_u), and each x4 to
    every walker's first in-run value. Every walker wedge then meets all
    w r_u of them: k w^2 r_u meeting states."""
    r = k + r_u + 1
    rels = [set() for _ in range(6)]
    for c in range(w):
        rels[1].add((-1 - c, c * w * r_u - 0.5))
    for b in range(w):
        rels[0].add((-1 + (w - b) / (w + 1), b))
        for c in range(w):
            for t in range(r_u):
                y2 = (c * w + b) * r_u + t
                rels[1].add((b, y2))
                rels[2].add((y2, c * r_u + t))
    for s in range(w * r_u):
        rels[3].add((s, s // r_u))
    for i in range(k):
        for t in range(r):
            rels[5].add((i * r + t, i))
        for b in range(w):
            rels[0].add((i, b))
        for cc in range(w):
            rels[4].add((cc, i * r))
    return rels


def part_wmerged(rows=((2, 16, 16), (3, 27, 27), (4, 64, 64))):
    """O1's meeting states on merged_walker_instance(w, k, r_u): against
    the count the construction makes, k w^2 r_u, and against W N, with
    the third steps, the two-phase, shared-states and fat-thin values and
    the route's cheapest against W^2 N."""
    print('Merged walkers: meeting states against their count, and the values', flush=True)
    for step, (w, k, r_u) in enumerate(rows, 1):
        rels = merged_walker_instance(w, k, r_u)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        detail = collections.Counter()
        two, held = hybrid_value(rels, 4 * wm, detail=detail)
        cheapest, routed_held, name, sizes = routed_value(rels)
        if not held == routed_held == cycle_count(rels):
            raise AssertionError(f'merged walkers {w, k, r_u}: wrong hexagon count')
        wn, ww = wm * n, wm * wm * n
        print(f'[{step}/{len(rows)} done] w {w} k {k} r_u {r_u} W {wm} N {n:>7} | meeting {detail["meeting"]} '
              f'against {k * w * w * r_u} ({detail["meeting"] / wn:6.3f} W N), products '
              f'{detail["products"] / wn:6.3f} W N | third {detail["third"] / ww:6.3f}, two-phase {two / ww:6.3f}, '
              f'shared states {sizes["two-phase shared states"] / ww:6.3f}, keyed backward '
              f'{sizes["two-phase keyed backward"] / ww:6.3f}, fat-thin {sizes["fat-thin"] / ww:6.3f}, '
              f'cheapest {name} {cheapest / ww:6.3f} W^2N', flush=True)


def entered_walker_instance(w, k, n, gap=2):
    """merged_walker_instance with every meeting value entered by up to w
    chains of R2 from each y1's values. Each y1 b has n values y2, one per
    time t in [b n / w, b n / w + n); chain c of R1 holds b's window of
    n / w times starting at (b + c) n / w, and within a time the y2 run in
    falling b, which keeps the cover on these chains. The y2 at time t goes
    to the meeting value t - i gap in chain i of R2, for i < w, so the
    chains are diagonals with one y2 per active y1 at each step. The
    meeting values split into w blocks of consecutive values, one per x4,
    and each x4 reaches every walker's first in-run value. Walkers' in-runs
    of k + max(n / w, block) + 1 keep their wedges the highest. Each walker
    wedge then meets every value of its y1's times by up to w chains
    (entered_counts)."""
    step = n // w
    zs = (2 * w - 1) * step
    block = -(-zs // w)
    r = k + max(step, block) + 1
    rels = [set() for _ in range(6)]
    for c in range(w):
        rels[1].add((-1 - c, c * step * w + w - 1.5))
    for b in range(w):
        rels[0].add((-1 + (w - b) / (w + 1), b))
        for t in range(b * step, (b + w) * step):
            y2 = t * w + w - 1 - b
            rels[1].add((b, y2))
            for i in range(w):
                if t - i * gap >= 0:
                    rels[2].add((y2, t - i * gap))
    for s in range(zs):
        rels[3].add((s, s // block))
    for i in range(k):
        for t in range(r):
            rels[5].add((i * r + t, i))
        for b in range(w):
            rels[0].add((i, b))
        for j in range(w):
            rels[4].add((j, i * r))
    return rels


def entered_counts(w, k, n, gap=2):
    """The meeting values and forward meeting states that
    entered_walker_instance(w, k, n, gap) makes, summed over its k w
    walker wedges: wedge b meets every value t - i gap >= 0 of its times t,
    once per i < w."""
    step = n // w
    values = states = 0
    for b in range(w):
        values += (b + w) * step - max(0, b * step - (w - 1) * gap)
        states += sum(min(w, t // gap + 1) for t in range(b * step, (b + w) * step))
    return k * values, k * states


def part_wentered(rows=((2, 16, 16), (3, 54, 81), (4, 128, 256))):
    """O1's meeting states against its meeting values on
    entered_walker_instance(w, k, n): both against the counts the
    construction makes (entered_counts), against W N, with the products,
    the two-phase value and its shared variants, fat-thin, joint and the
    route's cheapest against W^2 N."""
    print('Entered walkers: meeting values and states against their counts, and the values', flush=True)
    shared = ('two-phase shared states', 'two-phase shared merged', 'two-phase continuations',
              'two-phase shared values', 'two-phase continuations values', 'two-phase keyed backward')
    for step, (w, k, n) in enumerate(rows, 1):
        rels = entered_walker_instance(w, k, n)
        size = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        detail = collections.Counter()
        two, held = hybrid_value(rels, 4 * wm, detail=detail)
        cheapest, routed_held, name, sizes = routed_value(rels)
        if not held == routed_held == cycle_count(rels):
            raise AssertionError(f'entered walkers {w, k, n}: wrong hexagon count')
        values, states = entered_counts(w, k, n)
        wn, ww = wm * size, wm * wm * size
        print(f'[{step}/{len(rows)} done] w {w} k {k} n {n} W {wm} N {size:>7} | values {detail["meeting"]} '
              f'against {values} ({detail["meeting"] / wn:6.3f} W N), states {detail["fstates"]} against {states} '
              f'({detail["fstates"] / wn:6.3f} W N, backward {detail["bstates"] / wn:6.3f}), products '
              f'{detail["products"] / wn:6.3f} W N | two-phase {two / ww:6.3f}, '
              + ', '.join(f'{k_} {sizes[k_] / ww:6.3f}' for k_ in shared)
              + f', fat-thin {sizes["fat-thin"] / ww:6.3f}, joint {sizes["joint"] / ww:6.3f}, '
              f'cheapest {name} {cheapest / ww:6.3f} W^2N', flush=True)


def conveyor_walker_instance(w, k, r, private=False, junk=False):
    """k walkers, each with an in-run of P = r + k + w values whose first
    value takes every one of w backward hubs x4, and one tuple to each of
    w values y1, one chain per y1 as in merged_walker_instance. Every y1
    feeds every one of w values y2, and y2 m holds, in chain i of R2, the
    block m + i w of r meeting values, so the y2 tile all w^2 blocks.
    The first T = w (w + 1) / 2 blocks go to the backward hubs in the
    order 0 | 1, 0 | 2, 1, 0 | ... | w - 1, ..., 0: the cover then moves
    each chain up one hub per round, so hub j takes w - j runs of r from
    different chains, every wedge but the walkers' stays below r + k + w,
    and each of the k w walker wedges meets all T r values. With private,
    walker i has its own w values y1 (b k + i, one chain per b, set by
    sentinels below the first walker), each feeding all w values y2, so
    no two walker wedges share a first step; the walkers' in-runs grow
    to k w + r + w + 1 to stay above the y2, whose in-runs are k w. With
    junk as well, each private y1 also feeds a dead-end value y2 of its
    own, so no two walker wedges share a two-step level either."""
    big_p = k * w + r + w + 1 if private else r + k + w
    rels = [set() for _ in range(6)]
    for b in range(w):
        if private:
            rels[0].add((-1 + (w - b) / (w + 1), b * k - 0.5))
            for i in range(k):
                for m in range(w):
                    rels[1].add((b * k + i, m))
                if junk:
                    rels[1].add((b * k + i, w + b * k + i))
            continue
        rels[0].add((-1 + (w - b) / (w + 1), b))
        for m in range(w):
            rels[1].add((b, m))
    for i in range(w):
        rels[2].add((-1 - i, i * w * r - 0.5))
    for m in range(w):
        for i in range(w):
            block = m + i * w
            for t in range(r):
                rels[2].add((m, block * r + t))
    order = [j for rnd in range(w) for j in range(rnd, -1, -1)]
    for block, hub in enumerate(order):
        for t in range(r):
            rels[3].add((block * r + t, hub))
    for i in range(k):
        for t in range(big_p):
            rels[5].add((i * big_p + t, i))
        for b in range(w):
            rels[0].add((i, b * k + i if private else b))
        for hub in range(w):
            rels[4].add((hub, i * big_p))
    return rels


def part_wconveyor(rows=((2, 32, 32), (3, 64, 64), (4, 96, 96), (5, 128, 128)), private=False, junk=False):
    """O1's core on conveyor_walker_instance(w, k, r): the meeting values
    summed over the high wedges against the count the construction
    makes, k w^2 (w + 1) r / 2, and against W^2 N, the largest ratio of a
    wedge's popular meeting values to W L, and the two-phase value, its
    shared-values form, joint, fat-thin and the route's cheapest; with
    private, on the walkers with private first steps."""
    print(f'Conveyor walkers{" with private first steps" if private else ""}: meeting values summed against '
          f'their count', flush=True)
    for step, (w, k, r) in enumerate(rows, 1):
        rels = conveyor_walker_instance(w, k, r, private, junk)
        n = sum(len(rel) for rel in rels)
        wm = max(dilworth_width(rel) for rel in rels)
        detail, sets = collections.Counter(), []
        two, held = hybrid_value(rels, 4 * wm, detail=detail, meeting_sets=sets)
        cheapest, routed_held, name, sizes = routed_value(rels)
        if not held == routed_held == cycle_count(rels):
            raise AssertionError(f'conveyor walkers {w, k, r}: wrong hexagon count')
        total, popular, worst = popular_split(sets, wm)
        count = k * w * w * (w + 1) * r // 2
        ww = wm * wm * n
        print(f'[{step}/{len(rows)} done] w {w} k {k} r {r} W {wm} N {n:>7} | meeting values {detail["meeting"]} '
              f'against {count} ({detail["meeting"] / ww:6.3f} W^2N), popular {popular / ww:6.3f}, largest '
              f'popular / (W L) {worst:6.3f} | two-phase {two / ww:6.3f}, shared values '
              f'{sizes["two-phase shared values"] / ww:6.3f}, keyed backward '
              f'{sizes["two-phase keyed backward"] / ww:6.3f}, joint {sizes["joint"] / ww:6.3f}, fat-thin '
              f'{sizes["fat-thin"] / ww:6.3f}, cheapest {name} {cheapest / ww:6.3f} W^2N', flush=True)


def held_instance(w, holders, supergroups=None):
    """R9's cluster family (cluster_instance) with its values in
    `supergroups` super-groups of `holders` values (default w - 2, which
    keeps every relation of width w at 2 w holders for w = 3 to 5): the w rest
    starts of a super-group are each joined to all its values and to one
    dead end above them, so every rest start is held by `holders` values
    while R5 stays of width w, and every value still reaches every
    two-step value, so the holders of a rest start share its B contents.
    Each value is padded to lie above every y1, meeting value and rest
    start in degree."""
    s_count = max(1, w - 2) if supergroups is None else supergroups
    g_count = holders * s_count
    band = 2 * (w - 1)
    sets = [p for p in range(1 << w) if bin(p).count('1') >= 2]
    k_count = w * len(sets)
    starts = s_count * w
    part = -(-k_count // band)
    pad = max((1 << (w - 1)) - 1 + starts, band + part, holders + w + 1) + 1 - band - w
    y1_count = g_count + band - 1
    rels = [set() for _ in range(6)]
    for m in range(g_count):
        v = m * (w + 1)
        rels[0].update((v, y) for y in range(m, m + band))
        rels[0].update((v, y1_count + m * pad + t) for t in range(pad))
        rels[5].update(((m // holders) * w + i, v) for i in range(w))
        if m % holders == holders - 1:
            rels[5].update(((m // holders) * w + i, v + w - i) for i in range(w))
    for y in range(y1_count):
        lo = (y % band) * part
        rels[1].update((y, y2) for y2 in range(lo, min(lo + part, k_count)))
    for s in range(w):
        for idx, p in enumerate(sets):
            y2 = s * len(sets) + idx
            rels[2].update((y2, b * w + s) for b in range(w) if p >> b & 1)
    for j in range(w):
        for x5 in range(starts):
            x4 = j * starts + x5
            rels[4].add((x4, x5))
            rels[3].update((j * w + s, x4) for s in range(w))
    return rels


def idle_holders_instance(w, extra=None, groups=None):
    """R9's cluster family (cluster_instance) with `extra` (default w + 1)
    idle values after each value: each is joined to that value's w rest
    starts and has one fat forward run into y1 values of its own that lead
    nowhere, padded to lie above the rest starts in degree. Every rest
    start is then held by extra + 1 values, while its B contents are R9's,
    all reached through the one value that reaches two-step values. The
    idle values sit right after their value in X0 and their y1 values
    right after its padding in X1."""
    from multi_base_hexagon_startkey import cluster_instance
    e = w + 1 if extra is None else extra
    g_count = w * w if groups is None else groups
    base = cluster_instance(w, groups)
    y1_count = g_count + 2 * (w - 1) - 1
    pad = sum(1 for x, y in base[0] if x == 0 and y >= y1_count)
    q = e + 3
    stride, block = w + 1 + e, pad + e * q

    def place_x0(x):
        m, t = divmod(x, w + 1)
        return m * stride + (0 if t == 0 else e + t)

    def place_y1(y):
        if y < y1_count:
            return y
        m, t = divmod(y - y1_count, pad)
        return y1_count + m * block + t

    rels = [set(r) for r in base]
    rels[0] = {(place_x0(x), place_y1(y)) for x, y in base[0]}
    rels[5] = {(x5, place_x0(v)) for x5, v in base[5]}
    for m in range(g_count):
        for j in range(e):
            idle = m * stride + 1 + j
            rels[5].update((m * w + i, idle) for i in range(w))
            lo = y1_count + m * block + pad + j * q
            rels[0].update((idle, y) for y in range(lo, lo + q))
    return rels


def part_bmult():
    """Opposite-rest's B entries (every version of every distinct content)
    split by the multiplicity of their rest start, the querying values
    holding it: at most W, where start-keying costs at most W |Z(x5)| R
    entries, and above it; with the largest multiplicity and the values
    keyed by multiplicity and per value, on R8's, R9's, the tight, the
    held (held_instance) and the idle-holder (idle_holders_instance)
    families and random chain unions."""
    from multi_base_hexagon_startkey import cluster_instance, subsets_instance
    rng = random.Random(151)
    rows = [(f'subsets w={w}', lambda w=w: subsets_instance(w)) for w in (2, 3, 4)]
    rows += [(f'cluster w={w}', lambda w=w: cluster_instance(w)) for w in (3, 4, 5)]
    rows += [(f'tight w={w}', lambda w=w: tight_instance(w)) for w in (2, 3)]
    rows += [(f'chains w={w}', lambda w=w: [chain_union(rng, 512, w) for _ in range(6)]) for w in (3, 5)]
    rows += [(f'held w={w}', lambda w=w: held_instance(w, 2 * w)) for w in (3, 4, 5)]
    rows += [(f'idle w={w}', lambda w=w: idle_holders_instance(w)) for w in (3, 4, 5)]
    print("Opposite-rest's B entries by the multiplicity of their rest start", flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        users, parts = collections.defaultdict(set), {}
        startkey_value(rels, parts, mode='opposite', users=users)
        by_start = collections.Counter()
        for key, versions in parts['r_seen'].items():
            if key[0] == 'B':
                by_start[(key[1], (key[2] + (2 if key[1] == 'b' else 4)) % 6, key[4])] += sum(
                    len(content) for content in versions)
        low = sum(e for k, e in by_start.items() if len(users[k]) <= wm)
        high = sum(by_start.values()) - low
        top = max((len(users[k]) for k in by_start), default=0)
        want = cycle_count(rels)
        sizes = {}
        for mode in ('mult', 'mixed'):
            sizes[mode], held = startkey_value(rels, mode=mode)
            if held != want:
                raise AssertionError(f'{label} {mode}: held {held} of {want}')
        ww = wm * wm * n
        print(f'[{step}/{len(rows)} done] {label:<14} W {wm} N {n:>6} | B entries {sum(by_start.values()) / ww:6.3f} '
              f'W^2N: rest starts held by at most W values {low / ww:6.3f}, by more {high / ww:6.3f} | largest '
              f'multiplicity {top} | keyed by multiplicity {sizes["mult"] / ww:6.3f}, keyed per value '
              f'{sizes["mixed"] / ww:6.3f} W^2N', flush=True)


def shared_frontier(r0, r1):
    """Lemma T's quantities on R0 and R1 under the greedy minimum chain
    cover: the two-step values Q reached from every value that reaches any
    through a tuple of R0 fat at the value, those values P, the first
    steps Y1 they use, and the widths of R0 and R1."""
    succ = collections.defaultdict(set)
    for y1, y2 in r1:
        succ[y1].add(y2)
    fat_steps = collections.defaultdict(set)
    for chain in chain_partition(r0):
        counts = collections.Counter(x for x, _y in chain)
        for x, y1 in chain:
            if counts[x] >= 2 and succ[y1]:
                fat_steps[x].add(y1)
    reach = {v: set().union(*(succ[y1] for y1 in ys)) for v, ys in fat_steps.items()}
    q = set.intersection(*reach.values()) if reach else set()
    p = [v for v in reach if q and reach[v] >= q]
    y1s = set().union(*(fat_steps[v] for v in p)) if p else set()
    return q, p, y1s, dilworth_width(r0), dilworth_width(r1)


def part_lemmat():
    """Lemma T on R9's cluster family and the held family (held_instance):
    the values sharing one two-step frontier through tuples fat at the
    value, against the lemma's bound 2 w0 w1 (|Y1| + |Q|) / |Q|, w0 and w1
    the widths of R0 and R1."""
    from multi_base_hexagon_startkey import cluster_instance
    rows = [(f'cluster w={w}', lambda w=w: cluster_instance(w)) for w in (3, 4, 5, 6)]
    rows += [(f'held w={w}', lambda w=w: held_instance(w, 2 * w)) for w in (3, 4, 5, 6)]
    print('Lemma T: values sharing one two-step frontier against 2 w0 w1 (|Y1| + |Q|) / |Q|', flush=True)
    for label, make in rows:
        rels = make()
        q, p, y1s, w0, w1 = shared_frontier(rels[0], rels[1])
        bound = 2 * w0 * w1 * (len(y1s) + len(q)) / len(q)
        print(f'{label:<12} widths R0 {w0}, R1 {w1} | |Q| {len(q):>4}, |Y1| {len(y1s):>4} | values sharing it '
              f'{len(p):>4} against the bound {bound:7.1f} ({len(p) / bound:.3f})', flush=True)


def start_share_split(rels, by_x4=False, heavy_pairs=None, separated_pairs=None, covers=None, owned=None,
                      triples=None, pair_costs=None, pair_keys=None):
    """With by_x4, each pair (z, x5) counts once per x4 joining them, an
    upper bound on the fat-thin value's rest class before peeling, which
    pays each x4 once per value however many rest starts it reaches.
    Otherwise the start-keyed R part before hash-consing and peeling, read with
    X0 as the querying values: the sum over rest pairs (x5, v), thin at v
    and fat at x5, of |M(v) n Z(x5)|, M(v) the meeting values v reaches
    through a first tuple fat at v and Z(x5) those joined to x5 through an
    x4 thin at x4; split by meeting value and rest start (z, x5) into
    pairs reached by at most 2W holders of x5, by more with some two-step
    value shared between two of them, and by more through pairwise
    distinct two-step values (case (c)). heavy_pairs collects the (holder,
    meeting value) pairs of the pairs reached by more than 2W holders and
    separated_pairs those of case (c) alone, and owned the pairs (y2, x5) of case (c), y2 a two-step
    value through which a holder of x5 reaches one of x5's case (c) meeting values, and triples the
    case (c) triples (v, z, x5, y2), y2 the least two-step value through which v reaches z, and
    pair_costs one (holders, two-step values, fat x4) per pair (z, x5) of every class: the holders
    of x5 reaching z, start-keying's cost there, the two-step values into z they reach it through,
    opposite-rest's, and the x4 joining the pair whose tuple from z is fat at x4, each a version of
    R(z, x5) when x4 is processed. covers,
    when given, holds a chain cover per relation (None for the greedy one). Returns the three sums
    and W."""
    w = max(dilworth_width(r) for r in rels)
    runs = []
    for idx, rel in enumerate(rels):
        out_run, in_run, chain_of = collections.Counter(), collections.Counter(), {}
        cover = covers[idx] if covers and covers[idx] is not None else chain_partition(rel)
        for c, chain in enumerate(cover):
            for t in chain:
                chain_of[t] = c
                out_run[(t[0], c)] += 1
                in_run[(t[1], c)] += 1
        runs.append((out_run, in_run, chain_of))
    succ = [collections.defaultdict(set) for _ in range(6)]
    for i, rel in enumerate(rels):
        for x, y in rel:
            succ[i][x].add(y)
    o5, i5, c5 = runs[5]
    holders = collections.defaultdict(set)
    for x5, v in rels[5]:
        c = c5[(x5, v)]
        if i5[(v, c)] == 1 and o5[(x5, c)] >= 2:
            holders[x5].add(v)
    o4, _i4, c4 = runs[4]
    pred3 = collections.defaultdict(set)
    for z, x4 in rels[3]:
        pred3[x4].add(z)
    reach_x5 = collections.defaultdict(collections.Counter)
    reach_fat = collections.defaultdict(collections.Counter)
    _o3, i3, c3 = runs[3]
    for x4, x5 in rels[4]:
        if o4[(x4, c4[(x4, x5)])] == 1 and x5 in holders:
            for z in pred3[x4]:
                reach_x5[z][x5] += 1
                if i3[(x4, c3[(z, x4)])] >= 2:
                    reach_fat[z][x5] += 1
    o0, _i0, c0 = runs[0]
    witness = {}
    for v in {v for hs in holders.values() for v in hs}:
        y2s = set()
        for y1 in succ[0][v]:
            if o0[(v, c0[(v, y1)])] >= 2:
                y2s |= succ[1][y1]
        by_z = collections.defaultdict(set)
        for y2 in y2s:
            for z in succ[2][y2]:
                by_z[z].add(y2)
        witness[v] = by_z
    small = shared = distinct = 0
    for z, x5s in reach_x5.items():
        for x5, x4s in x5s.items():
            sets = [witness[v][z] for v in holders[x5] if z in witness[v]]
            count = len(sets) * (x4s if by_x4 else 1)
            if pair_costs is not None and sets:
                pair_costs.append((len(sets), len(set().union(*sets)), reach_fat[z][x5]))
            if pair_keys is not None and sets:
                pair_keys[(z, x5)] = (len(sets), len(set().union(*sets)), reach_fat[z][x5])
            if heavy_pairs is not None and len(sets) > 2 * w:
                heavy_pairs.update((v, z) for v in holders[x5] if z in witness[v])
            if len(sets) <= 2 * w:
                small += count
            elif sum(len(s) for s in sets) == len(set().union(*sets)):
                distinct += count
                if separated_pairs is not None:
                    separated_pairs.update((v, z) for v in holders[x5] if z in witness[v])
                if owned is not None:
                    owned.update((y2, x5) for v in holders[x5] if z in witness[v] for y2 in witness[v][z])
                if triples is not None:
                    triples.extend((v, z, x5, min(witness[v][z])) for v in holders[x5] if z in witness[v])
            else:
                shared += count
    return small, shared, distinct, w


def part_cshare(all_rotations=False, by_x4=False):
    """start_share_split on the refuting families and random chain unions,
    against W^2 N: how much of the start-keyed R part sits in case (c).
    With all_rotations, also the route's fixed families (cases), each
    class's largest value over the six querying domains; with 'hub', only
    the hub family at d = 16 to 128, over the six domains."""
    from multi_base_hexagon_startkey import cluster_instance, subsets_instance
    rows = [(f'tight w={w}', lambda w=w: tight_instance(w)) for w in (2, 3)]
    rows += [(f'subsets w={w}', lambda w=w: subsets_instance(w)) for w in (2, 3, 4)]
    rows += [(f'cluster w={w}', lambda w=w: cluster_instance(w)) for w in (3, 4, 5)]
    rows += [(f'held w={w}', lambda w=w: held_instance(w, 2 * w)) for w in (3, 4, 5)]
    rows += [(f'idle w={w}', lambda w=w: idle_holders_instance(w)) for w in (3, 4)]
    rows += [(f'closed w={w}', lambda w=w: closed_walker_instance(w)) for w in (2, 3)]
    rows += [(f'fanned w={w}', lambda w=w: fan_walker_instance(w, w ** 3, w ** 3, w * w)) for w in (2, 3)]
    rows += [(f'chains w={w}', lambda w=w: [chain_union(random.Random(131 + w * 6 + i), 1024, w)
                                            for i in range(6)]) for w in (4, 6, 8)]
    if isinstance(all_rotations, str) and all_rotations.endswith('.json'):
        with open(all_rotations, encoding='utf-8') as src:
            genome = {(i, c): (seed, run, hub_p, hub_frac) for i, c, seed, run, hub_p, hub_frac in json.load(src)}
        rows = [(f'genome m={mm}', lambda mm=mm: build(genome, mm)) for mm in (200, 400, 800, 1600, 3200)]
    elif all_rotations == 'hub':
        rows = [(f'hub d={d}', lambda d=d: hexagon_hub_instance(d)) for d in (16, 32, 64, 128)]
    elif all_rotations:
        rows += list(cases((2, 3)))
    if all_rotations == 'pairs':
        rows = [row for row in rows if not row[0].startswith('genome')]
        rows += [(f'conveyor w={w}', lambda w=w: conveyor_walker_instance(w, 32 * (w - 1), 32 * (w - 1)))
                 for w in (2, 3, 4)]
        rows += [(f'conveyor low w={w}', lambda w=w: conveyor_walker_instance(w, w, w)) for w in (2, 3, 4, 5)]
        print('Heavy (holder, meeting value) pairs, (z, x5) reached by more than 2W holders, and those of '
              'case (c), reached through pairwise distinct two-step values, against W N, largest over the six '
              'querying domains', flush=True)
        for step, (label, make) in enumerate(rows, 1):
            rels = make()
            n = sum(len(r) for r in rels)
            best, best_sep, w = 0, 0, 1
            for turn in range(6):
                pairs, separated = set(), set()
                w = start_share_split(rels[turn:] + rels[:turn], heavy_pairs=pairs,
                                      separated_pairs=separated)[3]
                best = max(best, len(pairs))
                best_sep = max(best_sep, len(separated))
            print(f'[{step}/{len(rows)} done] {label:<12} W {w} N {n:>7} | heavy pairs {best:>7} = '
                  f'{best / (w * n):7.4f} W N, case (c) {best_sep:>7} = {best_sep / (w * n):7.4f} W N',
                  flush=True)
        return
    print(('Fat-thin rest class before peeling' if by_x4 else 'Start-keyed R part before hash-consing')
          + ', by holders per (meeting value, rest start), against W^2 N'
          + (', largest over the six querying domains' if all_rotations else ''), flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        best = (0, 0, 0, 0)
        for turn in range(6 if all_rotations else 1):
            split = start_share_split(rels[turn:] + rels[:turn], by_x4)
            best = tuple(max(a, b) for a, b in zip(best, split))
        small, shared, distinct, w = best
        ww = w * w * n
        print(f'[{step}/{len(rows)} done] {label:<12} W {w} N {n:>7} | at most 2W holders {small / ww:7.3f}, more '
              f'sharing a two-step value {shared / ww:7.3f}, more through distinct ones (case (c)) '
              f'{distinct / ww:7.3f} W^2N', flush=True)


def part_lemmag(sizes=(4, 9, 16, 25, 36, 64)):
    """Lemma G on the n x n grid of values (i, j) joined to i by one
    relation and to j by another, the values ordered row-major,
    column-major and in row blocks of s = ceil(sqrt n) (block of i, then j,
    then i within the block): the widths of the two relations against the
    bound sqrt(n)."""
    print('Lemma G: widths of the two relations on an n x n grid, by order, against sqrt(n)', flush=True)
    for n in sizes:
        s = math.isqrt(n - 1) + 1
        cells = [(i, j) for i in range(n) for j in range(n)]
        orders = {'row-major': sorted(cells),
                  'column-major': sorted(cells, key=lambda c: (c[1], c[0])),
                  'row blocks': sorted(cells, key=lambda c: (c[0] // s, c[1], c[0] % s))}
        row = []
        for name, order in orders.items():
            to_i = {(rank, i) for rank, (i, _j) in enumerate(order)}
            to_j = {(rank, j) for rank, (_i, j) in enumerate(order)}
            row.append(f'{name} {dilworth_width(to_i)} and {dilworth_width(to_j)}')
        print(f'n {n:>3} sqrt(n) {math.sqrt(n):5.2f} | ' + ', '.join(row), flush=True)


def pooled_forward(w, pools, interleave):
    """R0 and R1 of `pools` copies of R9's forward block (cluster_instance's
    band tuples and R1, padding dropped), each copy with its own holders,
    first steps and two-step values. With interleave, every domain is
    ordered in blocks of ceil(sqrt(pools)) copies with the copy minor
    inside a block, as a design sharing meeting values across copies must
    order its two-step values (Lemma G); otherwise copy-major."""
    from multi_base_hexagon_startkey import cluster_instance
    base = cluster_instance(w)
    y1_count = w * w + 2 * (w - 1) - 1
    r0 = {(x, y) for x, y in base[0] if y < y1_count}
    s = math.isqrt(pools - 1) + 1

    def place(x, i):
        return ((i // s) * 10 ** 6 + x) * s + i % s if interleave else i * 10 ** 6 + x

    return ({(place(x, i), place(y, i)) for i in range(pools) for x, y in r0},
            {(place(x, i), place(y, i)) for i in range(pools) for x, y in base[1]})


def part_poolwidth():
    """The widths of pooled_forward's R0 and R1 for w^2 copies at w = 3 to
    5, copy-major against interleaved, beside w and w sqrt(copies)."""
    print("Pooled R9 forward blocks: R0 and R1 widths, copy-major against interleaved", flush=True)
    for w in (3, 4, 5):
        pools = w * w
        cells = []
        for interleave in (False, True):
            r0, r1 = pooled_forward(w, pools, interleave)
            cells.append(f'{"interleaved" if interleave else "copy-major"} R0 {dilworth_width(r0)}, '
                         f'R1 {dilworth_width(r1)}')
        print(f'w {w} copies {pools} | {"; ".join(cells)} | w {w}, w sqrt(copies) {w * math.isqrt(pools)}',
              flush=True)


def part_gsplit(labels=None):
    """The two-phase keyed backward value (hybrid_value share_halves 'g')
    on the refuting families (keyed_families, or those whose label is in
    labels): its size and its new G entries, split by whether the wedge's
    forward head was first seen at that wedge or shared with an earlier
    one, against W^2 N."""
    print('Two-phase keyed backward: new G entries under fresh and shared forward heads, against W^2 N',
          flush=True)
    rows = [row for row in keyed_families() if labels is None or row[0] in labels]
    for step, (label, w, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        detail = collections.Counter()
        size, held = hybrid_value(rels, 4 * wm, detail=detail, share_halves='g')
        if held != cycle_count(rels):
            raise AssertionError(f'{label} w={w}: held {held} hexagons')
        ww = wm * wm * n
        print(f'[{step}/{len(rows)} done] {label:<10} w {w} W {wm} N {n:>7} | keyed backward {size / ww:6.3f} | '
              f'new G entries under fresh heads {detail["g fresh head"] / ww:6.3f}, under shared heads '
              f'{detail["g shared head"] / ww:6.3f} W^2N', flush=True)


def part_gphase(path):
    """The two-phase value's wedge and fat-thin phases against W^2 N on a
    saved search genome regrown at 200, 400 and 800, with the hexagons
    checked against closed walks."""
    with open(path, encoding='utf-8') as src:
        genome = {(i, c): (seed, run, hub_p, hub_frac) for i, c, seed, run, hub_p, hub_frac in json.load(src)}
    for mm in (200, 400, 800):
        rels = build(genome, mm)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        parts = []
        two, held = hybrid_value(rels, 4 * wm, parts)
        if held != cycle_count(rels):
            raise AssertionError(f'm={mm}: held {held} hexagons')
        ww = wm * wm * n
        print(f'{os.path.basename(path)} m {mm} W {wm} N {n} | wedge phase {parts[0][0] / ww:.3f}, fat-thin phase '
              f'{(two - parts[0][0]) / ww:.3f} W^2N', flush=True)


def staircase_funnel(n, s, b, z_major=False):
    """A funnel not made of bicliques: value i runs fat into two first
    steps of its own, both joined to its s two-step values (i, j), and
    two-step value (i, j) joins meeting value i + j, so meeting value k is
    reached by values k - s + 1 .. k through distinct two-step values;
    meeting value k joins its own x4, which joins rest start k // b, and
    rest start q feeds every value whose window touches block q. With
    z_major, the two-step values are numbered by meeting value first."""
    rels = [set() for _ in range(6)]
    for i in range(n):
        rels[0].update({(i, 2 * i), (i, 2 * i + 1)})
        for j in range(s):
            y2 = (i + j) * s + j if z_major else i * s + j
            rels[1].update({(2 * i, y2), (2 * i + 1, y2)})
            rels[2].add((y2, i + j))
    for k in range(n + s - 1):
        rels[3].add((k, k))
        rels[4].add((k, k // b))
    for q in range((n + s - 2) // b + 1):
        rels[5].update((q, i) for i in range(max(0, q * b - s + 1), min(n, q * b + b)))
    return rels


def part_staircase():
    """staircase_funnel at s = 3w, b = w, n = 16 w^2: widths, the
    two-phase value's wedge and fat-thin phases against W^2 N (hexagons
    checked), and the heavy pairs against W N over the six domains."""
    for w, z_major in ((2, False), (3, False), (4, False), (2, True), (3, True), (4, True)):
        rels = staircase_funnel(16 * w * w, 3 * w, w, z_major)
        n = sum(len(r) for r in rels)
        widths = [dilworth_width(r) for r in rels]
        wm = max(widths)
        parts = []
        two, held = hybrid_value(rels, 4 * wm, parts)
        if held != cycle_count(rels):
            raise AssertionError(f'w={w}: held {held} hexagons')
        heavy = 0
        for turn in range(6):
            pairs = set()
            start_share_split(rels[turn:] + rels[:turn], heavy_pairs=pairs)
            heavy = max(heavy, len(pairs))
        ww = wm * wm * n
        print(f'w {w}{" z-major" if z_major else ""} widths {widths} N {n} | wedge {parts[0][0] / ww:.3f}, '
              f'fat-thin {(two - parts[0][0]) / ww:.3f} '
              f'W^2N | heavy pairs {heavy / (wm * n):.4f} W N', flush=True)


def shift_lattice(w, n, zeta=None, g=None, pad='leaves', stagger=False):
    """Sliding windows at every step, every wedge low. Holder i runs fat
    into blocks i .. i + w - 1 of two first steps (one chain each), block
    k joins hubs k + c w (one chain each), so holder i reaches hubs
    i .. i + w^2 - 1. Hub m holds, in chain c, the zeta meeting values of
    base m - c w^2, so each meeting value has w hubs w^2 apart and w^3
    consecutive holders reach it. Base b joins, in chain c, one x4 of run
    J(b) + c, J(b) = floor((b - w^2 + 1) / w), spread over the run's g x4;
    x4 of run j joins rest starts j + e w, and rest start k feeds holder
    runs k .. k + w - 1 of w holders, so run j leads back to holders
    j w .. j w + w^3 - 1. Holders are padded with private first steps to
    one above the largest other degree: with pad 'leaves' as one run of
    their own, a high wedge; with pad 'runs' spread over the holder's w
    runs into blocks, each run staying short, so no holder is mixed. With
    stagger, holder r w + s holds the rest starts r + a + [s >= w - a],
    one per chain a, so the holders of one run each miss a different one;
    run j then joins rest starts j + e (w + 1) and J(b) = floor(b / w),
    which keeps run j leading back to w^3 + w^2 consecutive holders."""
    zeta = 3 * w - 3 if zeta is None else zeta
    g = w if g is None else g
    ww = w * w
    rels = [set() for _ in range(6)]
    blocks = n + w - 1
    hubs = blocks + (w - 1) * w
    b_lo = -(w - 1) * ww
    shift = 0 if stagger else ww - 1
    step = w + 1 if stagger else w
    j_lo = (b_lo - shift) // w
    for i in range(n):
        for c in range(w):
            rels[0].update({(i, 2 * (i + c)), (i, 2 * (i + c) + 1)})
    for k in range(blocks):
        for c in range(w):
            rels[1].update({(2 * k, k + c * w), (2 * k + 1, k + c * w)})
    for m in range(hubs):
        for c in range(w):
            rels[2].update((m, (m - c * ww - b_lo) * zeta + t) for t in range(zeta))
    runs = set()
    for b in range(b_lo, hubs):
        j = (b - shift) // w
        for t in range(zeta):
            s = (((b - shift) % w) * zeta + t) * g // (w * zeta)
            for c in range(w):
                rels[3].add(((b - b_lo) * zeta + t, (j + c - j_lo) * g + s))
                runs.add(j + c)
    for j in runs:
        for s in range(g):
            rels[4].update(((j - j_lo) * g + s, j + e * step - j_lo) for e in range(w))
    targets = {j + e * step for j in runs for e in range(w)}
    if stagger:
        for i in range(n):
            r, s = divmod(i, w)
            rels[5].update((k - j_lo, i) for k in (r + a + (s >= w - a) for a in range(w)) if k in targets)
    else:
        for k in targets:
            for a in range(w):
                rels[5].update((k - j_lo, i) for i in range(max(0, (k + a) * w), min(n, (k + a + 1) * w)))
    deg = collections.Counter()
    for dom, rel in enumerate(rels):
        for x, y in rel:
            deg[(dom, x)] += 1
            deg[((dom + 1) % 6, y)] += 1
    top = max(d for (dom, _x), d in deg.items() if dom != 0)
    if pad == 'leaves':
        leaf = 2 * blocks
        for i in range(n):
            for _ in range(top + 1 - deg[(0, i)]):
                rels[0].add((i, leaf))
                leaf += 1
        return rels
    per = {i: max(0, (top + w - deg[(0, i)]) // w) for i in range(n)}
    slot = max(per.values())
    spread = w * slot + 2
    rels[0] = {(i, y * spread) for i, y in rels[0]}
    rels[1] = {(y * spread, m) for y, m in rels[1]}
    for i in range(n):
        for c in range(w):
            gap = (2 * (i + c) + 1) * spread + 1 + (w - 1 - c) * slot
            rels[0].update((i, gap + p) for p in range(per[i]))
    return rels


def part_shiftlattice(rows=None, route=False, pairs=False, pad='leaves', keyed=False, stagger=False):
    """shift_lattice at the given (w, n), padding and stagger: widths, N, the two-phase value's
    wedge and fat-thin phases and the fat-thin value against W^2 N, the
    hexagons checked against closed walks; with route, every value of the
    route and the cheapest; with pairs, the heavy (holder, meeting value)
    pairs against W N, the largest over the six querying domains. With
    keyed, only the joint value by part, the value keyed per value, the
    opposite-rest, start-keyed and start-keyed tree values, each checked
    against closed walks."""
    rows = rows or ((2, 32), (3, 108), (4, 256), (3, 216), (4, 512))
    for step, (w, n) in enumerate(rows, 1):
        rels = shift_lattice(w, n, pad=pad, stagger=stagger)
        size = sum(len(r) for r in rels)
        widths = [dilworth_width(r) for r in rels]
        wm = max(widths)
        ww = wm * wm * size
        if keyed:
            print(f'  row {step}/{len(rows)} w {w} n {n}: built, N {size}; joint next', flush=True)
            jparts = {}
            joint, joint_held = joint_value(rels, jparts)
            print(f'  row {step}/{len(rows)}: joint done; keyed per value next', flush=True)
            mixed, mixed_held = startkey_value(rels, mode='mixed')
            print(f'  row {step}/{len(rows)}: keyed per value done; opposite-rest next', flush=True)
            orest, orest_held = startkey_value(rels, mode='opposite')
            print(f'  row {step}/{len(rows)}: opposite-rest done; start-keyed next', flush=True)
            skey, skey_held = startkey_value(rels)
            print(f'  row {step}/{len(rows)}: start-keyed done; start-keyed tree next', flush=True)
            stree, stree_held = startkey_value(rels, mode='starttree')
            want = cycle_count(rels)
            if (joint_held, mixed_held, orest_held, skey_held, stree_held) != (want,) * 5:
                raise AssertionError(f'w={w} n={n}: held {joint_held}, {mixed_held}, {orest_held}, '
                                     f'{skey_held}, {stree_held} of {want}')
            kinds = ' '.join(f'{k} {v / ww:.3f}' for k, v in sorted(jparts['kinds'].items()))
            print(f'[{step}] w {w} n {n}{" stagger" if stagger else ""} widths {widths} N {size} | '
                  f'joint {joint / ww:.3f} (joins '
                  f'{jparts["local"] / ww:.3f}, shared {jparts["shared"] / ww:.3f}: {kinds}; rest '
                  f'{jparts["rest"] / ww:.3f}), keyed per value {mixed / ww:.3f}, opposite-rest '
                  f'{orest / ww:.3f}, start-keyed {skey / ww:.3f}, start-keyed tree {stree / ww:.3f} W^2N',
                  flush=True)
            continue
        print(f'  row {step}/{len(rows)} w {w} n {n}: built, N {size}, widths {widths}; two-phase next', flush=True)
        parts = []
        two, held = hybrid_value(rels, 4 * wm, parts)
        grouped_parts = []
        grouped, grouped_held = hybrid_value(rels, 4 * wm, grouped_parts, group_pairs=True)
        print(f'  row {step}/{len(rows)}: two-phase, split and grouped, done; closed walks next', flush=True)
        if held != cycle_count(rels) or grouped_held != held:
            raise AssertionError(f'w={w} n={n}: held {held} and {grouped_held} hexagons')
        print(f'  row {step}/{len(rows)}: hexagons checked; fat-thin next', flush=True)
        stats = []
        fat, fat_held = fat_thin_value(rels, stats)
        if fat_held != held:
            raise AssertionError(f'w={w} n={n}: fat-thin held {fat_held} of {held}')
        print(f'[{step}] w {w} n {n} pad {pad} widths {widths} N {size} hexagons {held} | '
              f'wedge {parts[0][0] / ww:.3f}, '
              f'fat-thin phase {(two - parts[0][0]) / ww:.3f} (grouped {(grouped - grouped_parts[0][0]) / ww:.3f}), '
              f'fat-thin {fat / ww:.3f} W^2N', flush=True)
        print(f'    fat-thin: meeting values of fat forward pieces {sum(s[4] for s in stats) / (wm * size):.3f} W N; '
              f'backward meeting edges from fat starts {sum(s[5] for s in stats) / ww:.3f}, from thin starts '
              f'{sum(s[6] for s in stats) / ww:.3f}, into heavy x4 {sum(s[3] for s in stats) / ww:.3f} W^2N',
              flush=True)
        if pairs:
            heavy = separated_best = 0
            for turn in range(6):
                found, separated = set(), set()
                start_share_split(rels[turn:] + rels[:turn], heavy_pairs=found, separated_pairs=separated)
                heavy = max(heavy, len(found))
                separated_best = max(separated_best, len(separated))
                print(f'  row {step}/{len(rows)}: heavy pairs, querying domain {turn} done', flush=True)
            print(f'    heavy pairs {heavy / (wm * size):.3f} W N, case (c) {separated_best} = '
                  f'{separated_best / (wm * size):.4f} W N', flush=True)
        if route:
            print(f'  row {step}/{len(rows)}: route next (twenty values)', flush=True)
            best, _held, name, sizes = routed_value(rels)
            print(f'    route {name} {best / ww:.3f} | ' +
                  ', '.join(f'{k} {v / ww:.3f}' for k, v in sorted(sizes.items(), key=lambda kv: kv[1])),
                  flush=True)


RUST_HEXAGON = os.environ.get('MULTI_BASE_HEXAGON_BIN') or os.path.join(
    os.path.dirname(os.path.abspath(__file__)), '..', '..', 'target', 'release',
    'multi-base-hexagon.exe' if os.name == 'nt' else 'multi-base-hexagon')
RUST_VALUES = {'fat-thin': lambda rels: fat_thin_value(rels), 'joint': lambda rels: joint_value(rels),
               'start-keyed': lambda rels: startkey_value(rels),
               'start-keyed-tree': lambda rels: startkey_value(rels, mode='starttree'),
               'opposite-rest': lambda rels: startkey_value(rels, mode='opposite'),
               'opposite-rest-split': lambda rels: startkey_value(rels, mode='opposite2'),
               'opposite-rest-split-tree': lambda rels: startkey_value(rels, mode='opposite2tree'),
               'keyed-joint': lambda rels: startkey_value(rels, mode='joint'),
               'keyed-per-value': lambda rels: startkey_value(rels, mode='mixed'),
               'keyed-per-value-tries': lambda rels: startkey_value(rels, mode='mixedtree')}


def dump_instance(rels, path):
    """Writes rels as lines 'r x y', the Rust checker's input."""
    with open(path, 'w', encoding='utf-8') as out:
        for r, rel in enumerate(rels):
            out.writelines(f'{r} {x} {y}\n' for x, y in sorted(rel))


def rust_price(path, names, fingerprint=False):
    """Runs crates/multi-base-hexagon (MULTI_BASE_HEXAGON_BIN, or the workspace's
    release build) on an instance file: N, the widths, the closed walks,
    and per value (size, hexagons held, seconds); with fingerprint, node
    contents are keyed by 128-bit fingerprints."""
    flags = ['--fingerprint'] if fingerprint else []
    done = subprocess.run([RUST_HEXAGON, path, *flags, *names], capture_output=True, text=True, check=True)
    n, widths, walks, values = None, None, None, {}
    for line in done.stdout.splitlines():
        head, *rest = line.split()
        if head == 'N':
            n = int(rest[0])
        elif head == 'widths':
            widths = [int(a) for a in rest]
        elif head == 'hexagons':
            walks = int(rest[0])
        elif head == 'value':
            values[rest[0]] = (int(rest[1]), int(rest[2]), float(rest[3]))
    return n, widths, walks, values


def rustcheck_rows():
    """The families the Rust checker is held to: the route's fixed
    families below 30 000 tuples, R9's cluster family at w = 3 and 4, and
    R16's shift lattice, plain and staggered, at w = 3."""
    from multi_base_hexagon_startkey import cluster_instance
    rows = [(label, make) for label, make in cases((2, 3, 4))]
    rows += [(f'cluster w={w}', lambda w=w: cluster_instance(w)) for w in (3, 4)]
    rows += [('shift w=3', lambda: shift_lattice(3, 108)), ('shift stagger w=3', lambda: shift_lattice(3, 108, stagger=True))]
    return rows


def part_rustcheck(limit=30000):
    """The Rust checker against the Python values with CANONICAL_TIES set:
    every value's size and hexagons held, the widths and the closed walks,
    on rustcheck_rows' families below `limit` tuples. Prints each family's
    mismatches, or that it agrees, with both sides' seconds."""
    import multi_base_frontier
    multi_base_frontier.CANONICAL_TIES = True
    path = os.path.join(os.environ.get('TEMP', '.'), 'multi_base_hexagon_check.txt')
    rows = rustcheck_rows()
    bad = 0
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        if n >= limit:
            print(f'[{step}/{len(rows)}] {label}: N {n} at or above {limit}, not checked', flush=True)
            continue
        dump_instance(rels, path)
        t0 = time.perf_counter()
        py = {name: fn(rels) for name, fn in RUST_VALUES.items()}
        walks = cycle_count(rels)
        widths = [dilworth_width(r) for r in rels]
        t_py = time.perf_counter() - t0
        rn, rwidths, rwalks, rvalues = rust_price(path, list(RUST_VALUES))
        t_rs = sum(s for _sz, _h, s in rvalues.values())
        diffs = []
        if (rn, rwidths, rwalks) != (n, widths, walks):
            diffs.append(f'N/widths/walks python {n}/{widths}/{walks} rust {rn}/{rwidths}/{rwalks}')
        for name, (size, held) in py.items():
            if name not in rvalues:
                diffs.append(f'{name} missing from rust')
                continue
            rsize, rheld, _secs = rvalues[name]
            if (rsize, rheld) != (size, held):
                diffs.append(f'{name} python {size}/{held} rust {rsize}/{rheld}')
        bad += bool(diffs)
        verdict = 'agrees' if not diffs else 'DIFFERS: ' + '; '.join(diffs)
        print(f'[{step}/{len(rows)}] {label} N {n}: {verdict} (python {t_py:.1f}s, rust {t_rs:.2f}s)', flush=True)
    print(f'{bad} famil{"y" if bad == 1 else "ies"} differ', flush=True)


def part_rustcluster(widths, names, fingerprint=False):
    """R9's cluster family built at each width and priced by the Rust
    checker on the given values (node contents keyed by fingerprint when
    asked): N, W, the closed walks, and each value against W^2 N with its
    seconds, beside cluster_count's N and B entries from the construction."""
    from multi_base_hexagon_startkey import cluster_instance
    path = os.path.join(os.environ.get('TEMP', '.'), 'multi_base_hexagon_cluster.txt')
    for step, w in enumerate(widths, 1):
        t0 = time.perf_counter()
        rels = cluster_instance(w)
        dump_instance(rels, path)
        del rels
        print(f'  [{step}/{len(widths)}] w {w}: built and written in {time.perf_counter() - t0:.1f}s; '
              f'rust next', flush=True)
        n, widths_r, walks, values = rust_price(path, names, fingerprint)
        wm = max(widths_r)
        ww = wm * wm * n
        cn, entries = cluster_count(w)
        print(f'[{step}/{len(widths)}] cluster w={w} N {n} (construction {cn}) W {wm} hexagons {walks} | B entries '
              f'{entries / ww:.3f} W^2N by construction | '
              + ', '.join(f'{k} {sz / ww:.3f} ({secs:.1f}s)' for k, (sz, _h, secs) in values.items()), flush=True)
        for k, (_sz, held, _secs) in values.items():
            if held != walks:
                raise AssertionError(f'cluster w={w}: {k} holds {held} of {walks} hexagons')


def part_rustshift(rows, stagger, names, fingerprint=False):
    """shift_lattice, plain or staggered, built at each (w, n) and priced
    by the Rust checker on the given values (node contents keyed by
    fingerprint when asked): N, W, the closed walks, and each value
    against W^2 N with its seconds."""
    path = os.path.join(os.environ.get('TEMP', '.'), 'multi_base_hexagon_shift.txt')
    for step, (w, n_holders) in enumerate(rows, 1):
        t0 = time.perf_counter()
        rels = shift_lattice(w, n_holders, stagger=stagger)
        dump_instance(rels, path)
        del rels
        print(f'  [{step}/{len(rows)}] w {w} n {n_holders}: built and written in {time.perf_counter() - t0:.1f}s; '
              f'rust next', flush=True)
        n, widths_r, walks, values = rust_price(path, names, fingerprint)
        wm = max(widths_r)
        ww = wm * wm * n
        print(f'[{step}/{len(rows)}] shift{" stagger" if stagger else ""} w={w} n={n_holders} N {n} widths '
              f'{widths_r} hexagons {walks} | '
              + ', '.join(f'{k} {sz / ww:.3f} ({secs:.1f}s)' for k, (sz, _h, secs) in values.items()), flush=True)
        for k, (_sz, held, _secs) in values.items():
            if held != walks:
                raise AssertionError(f'shift w={w}: {k} holds {held} of {walks} hexagons')


def part_tightlow():
    """The tight family with few alphas and short blocks (M = L = c w^2,
    c = 2 and 3), where its hubs' runs stay below the wedge threshold:
    the two-phase value's wedge phase and fat-thin phase against W^2 N,
    and the heavy (holder, meeting value) pairs against W N, the largest
    over the six querying domains."""
    print('Tight family with M = L = c w^2: wedge phase, fat-thin phase, heavy pairs', flush=True)
    for c, private in ((2, None), (3, None), (1, 'short'), (2, 'short'), (3, 'short'), (4, 'short'),
                       (6, 'short')):
        if private == 'short':
            print(f'  private hexagons per alpha cut to W - 1, so no alpha run reaches 2W:', flush=True)
        for w in (2, 3, 4, 5):
            rels = tight_instance(w, c * w * w, c * w * w, w if private == 'short' else None)
            n = sum(len(r) for r in rels)
            wm = max(dilworth_width(r) for r in rels)
            parts = []
            two, held = hybrid_value(rels, 4 * wm, parts)
            if held != cycle_count(rels):
                raise AssertionError(f'c={c} w={w}: held {held} hexagons')
            heavy = 0
            for turn in range(6):
                pairs = set()
                start_share_split(rels[turn:] + rels[:turn], heavy_pairs=pairs)
                heavy = max(heavy, len(pairs))
            ww = wm * wm * n
            print(f'c {c} w {w} W {wm} N {n:>7}{" short" if private else ""} | wedge phase {parts[0][0] / ww:6.3f}, '
                  f'fat-thin phase '
                  f'{(two - parts[0][0]) / ww:6.3f} W^2N | heavy pairs {heavy / (wm * n):7.4f} W N', flush=True)


def popular_split(sets, w):
    """From hybrid_value's meeting_sets and the width W: the meeting values
    summed over the high wedges, those among them met by more than W^2
    high wedges (popular), and the largest ratio, over the wedges, of a
    wedge's popular meeting values to W times its local degree."""
    met = collections.Counter((dom, z) for _local, dom, zs in sets for z in zs)
    total = sum(len(zs) for _local, _dom, zs in sets)
    popular, worst = 0, 0.0
    for local, dom, zs in sets:
        pop = sum(1 for z in zs if met[(dom, z)] > w * w)
        popular += pop
        worst = max(worst, pop / (w * local))
    return total, popular, worst


def part_mpop():
    """O1's core split by popularity: on the families refuting O1's terms
    (R10 to R13), the tight, grid and hub families and random chain
    unions, the meeting values summed over the high wedges against W^2 N,
    the popular ones (met by more than W^2 high wedges) among them, and
    the largest per-wedge ratio of popular meeting values to W L, which a
    proof through popularity would bound by a constant."""
    rng = random.Random(149)
    rows = [(f'closed w={w}', lambda w=w: closed_walker_instance(w)) for w in (2, 3, 4)]
    rows += [(f'fanned w={w}', lambda w=w: fan_walker_instance(w, w ** 3, w ** 3, w * w)) for w in (2, 3, 4)]
    rows += [(f'merged w={w}', lambda w=w: merged_walker_instance(w, w ** 3, w ** 3)) for w in (2, 3, 4)]
    rows += [(f'entered w={w}', lambda w=w: entered_walker_instance(w, 2 * w ** 3, w ** 4)) for w in (2, 3, 4)]
    rows += [(f'tight w={w}', lambda w=w: tight_instance(w)) for w in (2, 3, 4)]
    rows += [(f'grid w={w}', lambda w=w: grid_instance(w)) for w in (2, 4, 6)]
    rows += [('hub d=32', lambda: hexagon_hub_instance(32))]
    rows += [(f'chains w={w}', lambda w=w: [chain_union(rng, 512, w) for _ in range(6)]) for w in (2, 4, 6, 8)]
    print("O1's core: meeting values summed over the high wedges, split by popularity", flush=True)
    worst_all = 0.0
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        sets = []
        _size, held = hybrid_value(rels, 4 * wm, meeting_sets=sets)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        total, popular, worst = popular_split(sets, wm)
        worst_all = max(worst_all, worst)
        ww = wm * wm * n
        print(f'[{step}/{len(rows)} done] {label:<12} W {wm} N {n:>7} wedges {len(sets):>6} | meeting values '
              f'{total / ww:6.3f} W^2N, popular {popular / ww:6.3f}, the rest {(total - popular) / ww:6.3f} | '
              f'largest popular / (W L) {worst:6.3f} (all rows {worst_all:6.3f})', flush=True)


def keyed_families():
    """The refuting families as (label, w, maker): the tight family
    (Proposition J), R8's subsets, R9's cluster and the closed, fanned,
    merged and entered walkers (R10 to R13), by width, and each family
    but the closed walkers regrown at fixed width (label ending 2x): twice
    the alphas and runs, twice the value groups, or twice the walkers and
    runs; R9 with every rest start held by 2w values (label held,
    held_instance) or by w + 2 values of which one reaches two-step
    values (label idle, idle_holders_instance); and, beside them, random
    chain unions and bands over 1024
    values (labels chains and bands), where fat-thin is the cheapest
    value."""
    from multi_base_hexagon_startkey import cluster_instance, subsets_instance
    rows = [('tight', w, lambda w=w: tight_instance(w)) for w in (2, 3, 4)]
    rows += [('tight2x', w, lambda w=w: tight_instance(w, 2 * w ** 3, 4 * w ** 3)) for w in (2, 3)]
    rows += [('subsets', w, lambda w=w: subsets_instance(w)) for w in (2, 3, 4, 5)]
    rows += [('subsets2x', w, lambda w=w: subsets_instance(w, 2 * w ** 3, 4 * w ** 3)) for w in (3, 4)]
    rows += [('cluster', w, lambda w=w: cluster_instance(w)) for w in (3, 4, 5, 6)]
    rows += [('cluster2x', w, lambda w=w: cluster_instance(w, 2 * w * w)) for w in (4, 5)]
    rows += [('closed', w, lambda w=w: closed_walker_instance(w)) for w in (2, 3, 4)]
    rows += [('fanned', w, lambda w=w: fan_walker_instance(w, w ** 3, w ** 3, w * w)) for w in (2, 3, 4)]
    rows += [('fanned2x', w, lambda w=w: fan_walker_instance(w, 2 * w ** 3, 2 * w ** 3, w * w)) for w in (2, 3)]
    rows += [('merged', w, lambda w=w: merged_walker_instance(w, w ** 3, w ** 3)) for w in (2, 3, 4)]
    rows += [('merged2x', w, lambda w=w: merged_walker_instance(w, 2 * w ** 3, 2 * w ** 3)) for w in (2, 3)]
    rows += [('entered', w, lambda w=w: entered_walker_instance(w, 2 * w ** 3, w ** 4)) for w in (2, 3, 4)]
    rows += [('entered2x', w, lambda w=w: entered_walker_instance(w, 4 * w ** 3, 2 * w ** 4)) for w in (2, 3)]
    rows += [('held', w, lambda w=w: held_instance(w, 2 * w)) for w in (3, 4, 5)]
    rows += [('idle', w, lambda w=w: idle_holders_instance(w)) for w in (3, 4, 5)]
    rows += [('conveyor', w, lambda w=w: conveyor_walker_instance(w, 32 * (w - 1), 32 * (w - 1))) for w in (2, 3, 4)]
    rows += [('conveyorp', w, lambda w=w: conveyor_walker_instance(w, 32 * (w - 1) // w, 32 * (w - 1), True))
             for w in (2, 3, 4)]
    rows += [('chains', w, lambda w=w: [chain_union(random.Random(131 + w * 6 + i), 1024, w) for i in range(6)])
             for w in (4, 6, 8, 10, 12)]
    rows += [('bands', w, lambda w=w: [band(1024, w) for _ in range(6)]) for w in (4, 6, 8, 10, 12)]
    return rows


def part_keyed(labels=None):
    """The value keyed per querying value (startkey_value mode 'mixed')
    and per rest start (mode 'perstart') against the start-keyed,
    opposite-rest and joint keyings on every
    refuting family (keyed_families, or those whose label is in labels),
    against W^2 N, with the hexagons each holds checked against closed
    walks, and the largest keyed value seen."""
    print('Keyed per value on the refuting families, against W^2 N', flush=True)
    rows = [row for row in keyed_families() if labels is None or row[0] in labels]
    worst = 0.0
    for step, (label, w, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        want = cycle_count(rels)
        sizes = {}
        for mode in ('start', 'opposite', 'joint', 'mixed', 'perstart'):
            sizes[mode], held = startkey_value(rels, mode=mode)
            if held != want:
                raise AssertionError(f'{label} w={w} {mode}: held {held} of {want}')
        sizes['fat-thin'], held = fat_thin_value(rels)
        if held != want:
            raise AssertionError(f'{label} w={w} fat-thin: held {held} of {want}')
        ww = wm * wm * n
        worst = max(worst, sizes['mixed'] / ww)
        print(f'[{step}/{len(rows)} done] {label:<10} w {w} W {wm} N {n:>7} | keyed per value '
              f'{sizes["mixed"] / ww:6.3f}, per rest start {sizes["perstart"] / ww:6.3f} | start-keyed '
              f'{sizes["start"] / ww:6.3f}, opposite-rest {sizes["opposite"] / ww:6.3f}, joint '
              f'{sizes["joint"] / ww:6.3f}, fat-thin {sizes["fat-thin"] / ww:6.3f} W^2N | largest keyed '
              f'{worst:6.3f}', flush=True)


def subset_pairs_instance(k, m=None, r=None):
    """R8's family as SubsetClosers.lean states it: 2 k closers in pairs, m alphas (default 2^k)
    each taking one closer of each pair by its bits, a dummy on every closer, r meeting values per
    hub (default 2^k). Alpha a runs fat into two first steps 2 (c m + a) + e per chain c < 2 k,
    each joining the 2 k hubs c (2 k) + c2; hub h holds the meeting values h r + t, each joining the
    2 k values h (2 k) + c3 of the fourth domain, every one of them joined to every closer; closer
    2 i + b feeds alpha a when bit i of a is b. Each alpha is padded by private first steps past
    every other value's degree."""
    m = (1 << k) if m is None else m
    r = (1 << k) if r is None else r
    pad = 2 * m + r + 8 * k ** 3 + 2 * k + 2
    rels = [set() for _ in range(6)]
    for a in range(m):
        for c in range(2 * k):
            for e in range(2):
                x1 = 2 * (c * m + a) + e
                rels[0].add((a, x1))
                rels[1].update((x1, c * 2 * k + c2) for c2 in range(2 * k))
        rels[0].update((a, 4 * k * m + a * pad + p) for p in range(pad))
        rels[5].update((2 * i + ((a >> i) & 1), a) for i in range(k))
    for h in range(4 * k * k):
        for t in range(r):
            rels[2].add((h, h * r + t))
            rels[3].update((h * r + t, h * 2 * k + c3) for c3 in range(2 * k))
    rels[4].update((x4, j) for x4 in range(8 * k ** 3) for j in range(2 * k))
    rels[5].update((j, m + j) for j in range(2 * k))
    return rels


def both_kinds_instance(k, r=None):
    """Every value holds both kinds of rest start: R8's subset pairs (subset_pairs_instance(k,
    2^k, r)) with their alphas identified with the holders of R9's cluster family
    (cluster_instance(2 k, 2^k)). Start-keying and joint keying then pay R8's contents, keyed by an
    alpha's closer set, and opposite-rest keying pays R9's private B contents. Alpha a becomes the
    cluster holder's own number a (2 k + 1), so the cluster's dummies stay between consecutive
    alphas and both chain covers survive; R8's dummies follow the last alpha, and the cluster's
    values in the other five domains are moved above R8's."""
    from multi_base_hexagon_startkey import cluster_instance
    m = 1 << k
    step = 2 * k + 1
    r8 = subset_pairs_instance(k, m, r)
    r9 = cluster_instance(2 * k, m)

    def map0(x):
        return x * step if x < m else m * step + (x - m)

    top = [0] * 6
    for i in range(6):
        top[(i + 1) % 6] = max(top[(i + 1) % 6], max(t[1] for t in r8[i]) + 1)
        top[i] = max(top[i], max(t[0] for t in r8[i]) + 1)
    off = [0] + top[1:]
    rels = [set() for _ in range(6)]
    rels[0] = {(map0(a), x) for a, x in r8[0]} | {(v, y + off[1]) for v, y in r9[0]}
    for i in range(1, 5):
        rels[i] = set(r8[i]) | {(x + off[i], y + off[i + 1]) for x, y in r9[i]}
    rels[5] = {(x, map0(a)) for x, a in r8[5]} | {(x + off[5], v) for x, v in r9[5]}
    return rels


def part_bothkinds(ks=(2, 3)):
    """The value keyed per querying value on the family whose values hold both kinds of rest start
    (both_kinds_instance), against each uniform keying, and the same on R8's and R9's parts alone,
    with every value's hexagons checked against closed walks and absolute sizes beside W^2 N."""
    from multi_base_hexagon_startkey import cluster_instance
    print('Both kinds of rest start at every value: keyed per value against each keying', flush=True)
    for step, k in enumerate(ks, 1):
        pieces = {'R8 part': subset_pairs_instance(k), 'R9 part': cluster_instance(2 * k, 1 << k),
                  'both': both_kinds_instance(k)}
        cells = []
        for label, rels in pieces.items():
            n = sum(len(x) for x in rels)
            wm = max(dilworth_width(x) for x in rels)
            want = cycle_count(rels)
            sizes = {}
            for mode in ('start', 'opposite', 'joint', 'mixed'):
                sizes[mode], held = startkey_value(rels, mode=mode)
                if held != want:
                    raise AssertionError(f'{label} k={k} {mode}: held {held} of {want}')
            ww = wm * wm * n
            cells.append(f'{label} W {wm} N {n}: ' + ', '.join(
                f'{md} {sizes[md]} ({sizes[md] / ww:.4f})' for md in sizes))
        print(f'[{step}/{len(ks)} done] k={k} | ' + ' | '.join(cells), flush=True)


def mixed_family_instance(k8, k9, copies, r):
    """The family MixedKeying.lean states, with its chain cover. The M = copies (2 k9)^2 holders,
    holder a at a (2 k9 + 1) of X0, are R8's alphas (k8 pairs of closers, alpha a taking one of
    each pair by its bits, so M <= 2^k8; a dummy on every closer; (2 k8)^2 hubs of r meeting values
    each, every hub reached by every alpha) and, copy c holding the holders c (2 k9)^2 to
    (c + 1) (2 k9)^2 - 1, the holders of `copies` disjoint copies of ClusterRows' family (2 k9
    chains of R2, 2^k9 sets per segment, a band of 2 k9 values y1 per holder, 2 k9 private rest
    starts per holder, each feeding the holder and a dummy of its own). Each holder is padded by one
    run past every other value's degree. R8's values lie below the copies' in X1 to X5, so R1 to
    R4 share chains between the two; R0 and R5 keep them apart: chain c < 2 k8 for R8's first steps
    and closers, 2 k8 + (a mod 2 k9) for holder a's band, 2 k8 + i for private rest start i, and
    2 k8 + 2 k9 for the padding. Returns the relations, the cover, and the holders' X0 values."""
    def closer(a, i):
        return 2 * i + ((a >> i) & 1)
    hh = (2 * k9) ** 2
    m = copies * hh
    if m > (1 << k8):
        raise ValueError(f'{m} holders need {m} distinct closer sets, more than 2^{k8}')
    x = 1 << k9
    x5 = hh * 2 * k9
    p0 = hh + 2 * k9
    tt = 2 * k9 * x
    zc = (2 * k9) ** 2
    fc = 2 * k9 * x5
    y1 = 4 * k8 * m
    t0 = (2 * k8) ** 2
    z0 = t0 * r
    f0 = (2 * k8) ** 3
    s0 = 2 * k8
    top = 2 * m + r + x + x5 + f0 + 2 * k8 + 3 * k9 + 3
    pad = top + 1
    pb = y1 + copies * p0
    step = 2 * k9 + 1
    rels = [set() for _ in range(6)]
    for a in range(m):
        q, loc = divmod(a, hh)
        for c in range(2 * k8):
            for e in range(2):
                rels[0].add((a * step, 2 * (c * m + a) + e))
                rels[1].update((2 * (c * m + a) + e, c * 2 * k8 + c2) for c2 in range(2 * k8))
        rels[0].update((a * step, y1 + q * p0 + loc + c) for c in range(2 * k9))
        rels[0].update((a * step, pb + a * pad + p) for p in range(pad))
        rels[5].update((closer(a, i), a * step) for i in range(k8))
        for i in range(2 * k9):
            rels[5].update({(s0 + a * 2 * k9 + i, a * step), (s0 + a * 2 * k9 + i, a * step + 1 + i)})
    for h in range(t0):
        for u in range(r):
            rels[2].add((h, h * r + u))
            rels[3].update((h * r + u, h * 2 * k8 + c3) for c3 in range(2 * k8))
    rels[4].update((x4, j) for x4 in range(f0) for j in range(2 * k8))
    rels[5].update((j, m * step + j) for j in range(2 * k8))
    for q in range(copies):
        for y in range(p0):
            rels[1].update((y1 + q * p0 + y, t0 + q * tt + (y % (2 * k9)) * x + p) for p in range(x))
        for s in range(2 * k9):
            for p in range(x):
                rels[2].update((t0 + q * tt + s * x + p, z0 + q * zc + closer(p, i) * 2 * k9 + s)
                               for i in range(k9))
        for b in range(2 * k9):
            for s in range(2 * k9):
                rels[3].update((z0 + q * zc + b * 2 * k9 + s, f0 + q * fc + b * x5 + xx) for xx in range(x5))
            rels[4].update((f0 + q * fc + b * x5 + xx, s0 + q * x5 + xx) for xx in range(x5))

    def ch(i, t):
        if i == 0:
            if t[1] < y1:
                return t[1] // 2 // m
            return 2 * k8 + (t[0] // step) % (2 * k9) if t[1] < pb else 2 * k8 + 2 * k9
        if i == 1:
            return t[1] % (2 * k8) if t[0] < y1 else ((t[0] - y1) % p0) // (2 * k9)
        if i == 2:
            return 0 if t[0] < t0 else ((t[1] - z0) % zc) // (2 * k9)
        if i == 3:
            return t[1] % (2 * k8) if t[0] < z0 else (t[0] - z0) % (2 * k9)
        if i == 4:
            return t[1] if t[0] < f0 else ((t[0] - f0) % fc) // x5
        return t[0] if t[0] < s0 else 2 * k8 + (t[0] - s0) % (2 * k9)

    covers = []
    for i, rel in enumerate(rels):
        chains = collections.defaultdict(list)
        for t in rel:
            chains[ch(i, t)].append(t)
        for c, chain in chains.items():
            chain.sort()
            for t, t2 in zip(chain, chain[1:]):
                if t2[1] < t[1]:
                    raise AssertionError(f'R{i} chain {c}: {t} and {t2} are not comparable')
        if max(chains) >= 2 * k8 + 2 * k9 + 1:
            raise AssertionError(f'R{i}: chain {max(chains)} past the cover')
        covers.append([chains[c] for c in sorted(chains)])
    deg = collections.Counter()
    for i, rel in enumerate(rels):
        for a, b in rel:
            deg[(i, a)] += 1
            deg[((i + 1) % 6, b)] += 1
    held = {(0, a * step) for a in range(m)}
    low = min(deg[v] for v in held)
    high = max(d for v, d in deg.items() if v not in held)
    if not high <= top < low:
        raise AssertionError(f'degrees: other values reach {high}, holders start at {low}, top {top}')
    return rels, covers, [a * step for a in range(m)]


def part_mixedfamily(params=((2, 1, 1, 4), (3, 1, 2, 8), (4, 2, 1, 16))):
    """The value keyed per value on mixed_family_instance(k8, k9, copies, r) with its stated
    cover, against each uniform keying and the bound MixedKeying.lean proves per holder: under
    start-keying a holder makes (2 k8)^2 r U contents of k8 rest entries, under joint keying as
    many of 2 k8 entries, under opposite-rest (2 k9)^2 2^k9 B contents of k9 entries, all its own,
    so the value's shared nodes cost at least the holders times the cheapest of the three node
    costs. Every value's hexagons are checked against closed walks, and sizes are given against
    the cover's chains squared times N."""
    print('Mixed family: the value keyed per value against its bound per holder', flush=True)
    for step, (k8, k9, copies, r) in enumerate(params, 1):
        rels, covers, holders = mixed_family_instance(k8, k9, copies, r)
        n = sum(len(x) for x in rels)
        w_cover = 2 * k8 + 2 * k9 + 1
        wm = max(dilworth_width(x) for x in rels)
        want = cycle_count(rels)
        sizes, shared = {}, {}
        for mode in ('start', 'opposite', 'joint', 'mixed'):
            parts = {}
            sizes[mode], held = startkey_value(rels, parts=parts, mode=mode, covers=covers)
            if held != want:
                raise AssertionError(f'{(k8, k9, copies, r)} {mode}: held {held} of {want}')
            shared[mode] = parts['shared']
            print(f'  k8 {k8} k9 {k9} copies {copies} r {r} (N {n}): {mode} done, shared nodes '
                  f'{shared[mode]}', flush=True)
        per = {'start': (2 * k8) ** 2 * r * (1 + 2 * k8), 'joint': (2 * k8) ** 2 * r * (1 + 4 * k8),
               'opposite': (2 * k9) ** 2 * (1 << k9) * (1 + 2 * k9)}
        bound = len(holders) * min(per.values())
        if shared['mixed'] < bound:
            raise AssertionError(f'{(k8, k9, copies, r)}: shared nodes {shared["mixed"]} below {bound}')
        ww = w_cover * w_cover * n
        print(f'[{step}/{len(params)} done] k8 {k8} k9 {k9} copies {copies} r {r}: holders '
              f'{len(holders)}, N {n}, cover {w_cover} chains, width {wm} | shared nodes ' +
              ', '.join(f'{md} {shared[md]}' for md in shared) + f' | bound {bound} | values ' +
              ', '.join(f'{md} {sizes[md] / ww:.4f}' for md in sizes) + ' of cover^2 N', flush=True)


def lockin_instance(k, d, m=None, r=None):
    """R8's subset closers with each meeting value reached from d hubs and each value of the
    fourth domain feeding one closer: alpha a < m (default 2^k) runs fat into two first steps
    2 (c m + a) + e per chain c < 2 k, each joining the hubs c (2 k) + c2; hub h joins the r
    meeting values (default 2^k) b r + u of the blocks b from h - d + 1 to h, a band of d chains;
    meeting value b r + u joins the 2 k values b (2 k) + c of the fourth domain, chain c; value
    b (2 k) + c feeds closer c alone, so R(z, c) differs per closer; closer 2 i + bit i of a feeds
    alpha a, and each closer a dummy. Each alpha is padded past every other value's degree.
    Returns the relations, the cover (R8's chains, R2's band by h mod d), and the alphas."""
    m = (1 << k) if m is None else m
    r = (1 << k) if r is None else r
    hubs = 4 * k * k
    rels = [set() for _ in range(6)]
    for a in range(m):
        for c in range(2 * k):
            for e in range(2):
                rels[0].add((a, 2 * (c * m + a) + e))
                rels[1].update((2 * (c * m + a) + e, c * 2 * k + c2) for c2 in range(2 * k))
        rels[5].update((2 * i + ((a >> i) & 1), a) for i in range(k))
    for h in range(hubs):
        for b in range(max(0, h - d + 1), h + 1):
            rels[2].update((h, b * r + u) for u in range(r))
    for b in range(hubs):
        for u in range(r):
            rels[3].update((b * r + u, b * 2 * k + c) for c in range(2 * k))
        rels[4].update((b * 2 * k + c, c) for c in range(2 * k))
    rels[5].update((j, m + j) for j in range(2 * k))
    deg = collections.Counter()
    for i, rel in enumerate(rels):
        for x, y in rel:
            deg[(i, x)] += 1
            deg[((i + 1) % 6, y)] += 1
    top = max(v for (dom, x), v in deg.items() if not (dom == 0 and x < m))
    pad = top + 1
    base = 4 * k * m
    for a in range(m):
        rels[0].update((a, base + a * pad + p) for p in range(pad))

    def ch(i, t):
        if i == 0:
            return t[1] // 2 // m if t[1] < base else 2 * k
        if i == 1 or i == 3:
            return t[1] % (2 * k)
        if i == 2:
            return t[0] % d
        if i == 4:
            return t[1]
        return t[0]

    covers = []
    for i, rel in enumerate(rels):
        chains = collections.defaultdict(list)
        for t in rel:
            chains[ch(i, t)].append(t)
        for c, chain in chains.items():
            chain.sort()
            for t, t2 in zip(chain, chain[1:]):
                if t2[1] < t[1]:
                    raise AssertionError(f'R{i} chain {c}: {t} and {t2} are not comparable')
        covers.append([chains[c] for c in sorted(chains)])
    return rels, covers, list(range(m))


def part_lockin(params=((4, 1), (4, 3), (5, 3))):
    """The greedy keyings on lockin_instance(k, d) with its stated cover: each uniform keying,
    the value keyed per value and the value keyed per rest start, against the cover's chains
    squared times N, every value's hexagons checked against closed walks."""
    print('Lock-in family: uniform keyings against the greedy per-value and per-rest-start ones',
          flush=True)
    for step, (k, d) in enumerate(params, 1):
        rels, covers, _alphas = lockin_instance(k, d)
        n = sum(len(x) for x in rels)
        w_cover = max(len(c) for c in covers)
        want = cycle_count(rels)
        sizes = {}
        for mode in ('start', 'opposite', 'joint', 'mixed', 'perstart'):
            t0 = time.time()
            sizes[mode], held = startkey_value(rels, mode=mode, covers=covers)
            if held != want:
                raise AssertionError(f'{(k, d)} {mode}: held {held} of {want}')
            print(f'  k {k} d {d} (N {n}): {mode} {sizes[mode]} in {time.time() - t0:.0f}s',
                  flush=True)
        ww = w_cover * w_cover * n
        print(f'[{step}/{len(params)} done] k {k} d {d} N {n} cover {w_cover} chains | ' +
              ', '.join(f'{md} {sizes[md] / ww:.4f}' for md in sizes) + ' of cover^2 N', flush=True)


def idle_lean_instance(k):
    """The family MultKeying.lean states (IdleHolders.rel), with its cover (IdleHolders.ch): R9's
    cluster family as ClusterRows.lean states it, holder m at m stride of X0 with its 2 k dummies
    after it and then 2 k + 1 idle values, each idle value joined to the holder's 2 k rest starts
    and running into 2 k + 4 dead ends placed after the holder's padding in X1. Returns the
    relations and the cover."""
    def closer(a, i):
        return 2 * i + ((a >> i) & 1)
    tk = 2 * k
    hh = tk * tk
    x5 = hh * tk
    p0 = hh + tk
    ei = tk + 1
    qq = ei + 3
    stride = tk + 1 + ei
    pad = (1 << k) + x5 + 6 * k + 6 + 1
    blk = pad + ei * qq
    rels = [set() for _ in range(6)]
    for m in range(hh):
        rels[0].update((m * stride, m + c) for c in range(tk))
        rels[0].update((m * stride, p0 + m * blk + p) for p in range(pad))
        for j in range(ei):
            rels[0].update((m * stride + tk + 1 + j, p0 + m * blk + pad + j * qq + q) for q in range(qq))
        for i in range(tk):
            rels[5].update({(m * tk + i, m * stride), (m * tk + i, m * stride + 1 + i)})
            rels[5].update((m * tk + i, m * stride + tk + 1 + j) for j in range(ei))
    for y in range(p0):
        rels[1].update((y, (y % tk) * (1 << k) + p) for p in range(1 << k))
    for s in range(tk):
        for p in range(1 << k):
            rels[2].update((s * (1 << k) + p, closer(p, i) * tk + s) for i in range(k))
    for b in range(tk):
        for s in range(tk):
            rels[3].update((b * tk + s, b * x5 + x) for x in range(x5))
        rels[4].update((b * x5 + x, x) for x in range(x5))

    def ch(i, t):
        if i == 0:
            return (t[0] // stride) % tk if t[1] < p0 else tk
        if i == 1:
            return t[0] // tk
        if i == 2:
            return t[1] // tk
        if i == 3:
            return t[0] % tk
        if i == 4:
            return t[0] // x5
        return t[0] % tk

    covers = []
    for i, rel in enumerate(rels):
        chains = collections.defaultdict(list)
        for t in rel:
            chains[ch(i, t)].append(t)
        for c, chain in chains.items():
            chain.sort()
            for t, t2 in zip(chain, chain[1:]):
                if t2[1] < t[1]:
                    raise AssertionError(f'R{i} chain {c}: {t} and {t2} are not comparable')
        covers.append([chains[c] for c in sorted(chains)])
    return rels, covers


def part_idlelean(ks=(2, 3)):
    """The value keyed by multiplicity on idle_lean_instance(k) with its stated cover: the
    threshold (the largest dilworth_width), the fewest values holding one of a holder's rest
    starts, and each keying against the cover's chains squared times N, every value's hexagons
    checked against closed walks."""
    print('Idle-holder family as MultKeying.lean states it: the value keyed by multiplicity',
          flush=True)
    for step, k in enumerate(ks, 1):
        rels, covers = idle_lean_instance(k)
        n = sum(len(x) for x in rels)
        w_cover = max(len(c) for c in covers)
        limit = max(dilworth_width(r) for r in rels)
        held = collections.defaultdict(set)
        startkey_value(rels, mode='opposite', users=held, covers=covers)
        fewest = min(len(v) for key, v in held.items() if key[0] == 'b' and key[1] == 5)
        want = cycle_count(rels)
        sizes = {}
        for mode in ('start', 'opposite', 'joint', 'mult'):
            t0 = time.time()
            sizes[mode], got = startkey_value(rels, mode=mode, covers=covers)
            if got != want:
                raise AssertionError(f'k {k} {mode}: held {got} of {want}')
            print(f'  k {k} (N {n}): {mode} {sizes[mode]} in {time.time() - t0:.0f}s', flush=True)
        ww = w_cover * w_cover * n
        print(f'[{step}/{len(ks)} done] k {k} N {n} cover {w_cover} chains, threshold {limit}, '
              f'fewest holders of a rest start {fewest} | ' +
              ', '.join(f'{md} {sizes[md] / ww:.4f}' for md in sizes) + ' of cover^2 N', flush=True)


def content_key_instance(h, blocks):
    """O2's construction for the content-keyed unions of Q references, with 2 h chains: in each
    block, a two-step hub y2 joins one meeting value z_S per set S of the second h chains; z_S
    joins the block's hub x4_c of every chain c in C(S), the first h chains and S, by a tuple thin
    at z and fat at x4_c (inside); x4_c joins the block's rest start s_c thin at x4_c; s_c feeds,
    fat at s_c and thin at the value, every value v_T of the block with c in D(T), the second h
    chains and T, one value per set T of the first h chains; v_T runs fat into two y1 values of
    its own, each joining the block's y2, and is padded past y2's degree, 3 2^h, which the degree
    order needs for v_T's walk and rest starts to be live at its turn. C(S) and D(T) meet in
    S and T, so every set U of the 2 h chains is one pair's union. Returns the relations and the
    cover."""
    tk, nh = 2 * h, 1 << h
    pad = 3 * nh + 1
    nv = blocks * nh
    base1 = 2 * nv
    rels = [set() for _ in range(6)]
    for b in range(blocks):
        for t in range(nh):
            v = b * nh + t
            rels[0].update((v, 2 * v + e) for e in range(2))
            rels[0].update((v, base1 + v * pad + p) for p in range(pad))
            rels[1].update((2 * v + e, b) for e in range(2))
            for c in range(tk):
                if c >= h or (t >> c) & 1:
                    rels[5].add((b * tk + c, v))
        for s in range(nh):
            z = b * nh + s
            rels[2].add((b, z))
            for c in range(tk):
                if c < h or (s >> (c - h)) & 1:
                    rels[3].add((z, b * tk + c))
        for c in range(tk):
            rels[4].add((b * tk + c, b * tk + c))

    def ch(i, t):
        if i == 0:
            return 0 if t[1] < base1 else 1
        if i == 3:
            return t[1] % tk
        if i == 5:
            return t[0] % tk
        return 0

    covers = []
    for i, rel in enumerate(rels):
        chains = collections.defaultdict(list)
        for t in rel:
            chains[ch(i, t)].append(t)
        for c, chain in chains.items():
            chain.sort()
            for t, t2 in zip(chain, chain[1:]):
                if t2[1] < t[1]:
                    raise AssertionError(f'R{i} chain {c}: {t} and {t2} are not comparable')
        covers.append([chains[c] for c in sorted(chains)])
    return rels, covers


def part_contentkey(hs=(2, 3, 4, 5, 6), blocks=2):
    """O2's construction (content_key_instance) run: the content-keyed unions of Q references
    beyond the first (q_tally's extra_distinct) against the count 4^h (h - 1) + 1 per block that
    every set of the 2 h chains being one union gives, and against N and W^2 N for the cover's
    2 h chains, every value's hexagons checked against closed walks."""
    from multi_base_hexagon_startkey import new_q
    print("O2's construction for the content key: unions of Q references by content", flush=True)
    for step, h in enumerate(hs, 1):
        rels, covers = content_key_instance(h, blocks)
        n = sum(len(x) for x in rels)
        w_cover = max(len(c) for c in covers)
        parts, q = {}, new_q()
        t0 = time.time()
        _size, held = startkey_value(rels, parts, q, covers=covers)
        if held != cycle_count(rels):
            raise AssertionError(f'h {h}: wrong hexagon count')
        t = q['tally']
        want = blocks * ((1 << (2 * h)) * (h - 1) + 1)
        ww = w_cover * w_cover * n
        print(f'[{step}/{len(hs)} done] h {h} blocks {blocks} N {n} cover {w_cover} chains in '
              f'{time.time() - t0:.0f}s | content key beyond one {t["extra_distinct"]} (counted {want}), '
              f'{t["extra_distinct"] / n:.3f} N, {t["extra_distinct"] / ww:.4f} W^2N | with z '
              f'{t["extra_distinct_z"] / ww:.4f} W^2N | start-keyed excess '
              f'{parts["extra_distinct"] / ww:.4f} W^2N', flush=True)


def part_wclosed(widths=(2, 3, 4, 5, 6)):
    """O1 on the closed walker family (closed_walker_instance, 4 blocks):
    its useful two-step states against the count the construction makes,
    4 w^3 (w (w^2 + 4 w) + 1), and against W N, with the meeting states
    and products against W N, the third steps, the two-phase and
    fat-thin values and the route's cheapest against W^2 N."""
    print('Closed walkers: useful two-step states against their count, and the wedge phase', flush=True)
    for step, w in enumerate(widths, 1):
        rels = closed_walker_instance(w)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        detail = collections.Counter()
        two, held = hybrid_value(rels, 4 * wm, detail=detail)
        cheapest, routed_held, name, sizes = routed_value(rels)
        if not held == routed_held == cycle_count(rels):
            raise AssertionError(f'closed walkers w={w}: wrong hexagon count')
        count = 4 * w ** 3 * (w * (w * w + 4 * w) + 1)
        wn, ww = wm * n, wm * wm * n
        print(f'[{step}/{len(widths)} done] w {w} W {wm} N {n:>7} | useful {detail["useful"]} against {count} '
              f'({detail["useful"] / wn:6.3f} W N), meeting {detail["meeting"] / wn:6.3f}, products '
              f'{detail["products"] / wn:6.3f} W N | third steps {detail["third"] / ww:6.3f}, two-phase '
              f'{two / ww:6.3f}, fat-thin {sizes["fat-thin"] / ww:6.3f}, cheapest {name} {cheapest / ww:6.3f} W^2N',
              flush=True)


def part_wmeet():
    """The terms of Lemma A's bound on the wedge phase's third steps: its
    meeting values, two-step states, useful two-step states (with a third
    step into a meeting value) and products against W N, and the third
    steps and the two-phase value against W^2 N."""
    rows = [(f'walkers w={w}', lambda w=w: walker_instance(w)) for w in (2, 3, 4, 5)]
    rows += cases((2, 3, 4, 5))
    rows += [(f'thinthin w={w}', lambda w=w: thinthin_instance(w)) for w in (4, 5)]
    rows += [(f'fan-in fat k={k}', lambda k=k: fanin_instance(k, 8, fat=True)) for k in (64, 256)]
    rows += [(f'tight low w={w}', lambda w=w: tight_instance(w, private=4 * (w + 1))) for w in (3, 4, 5)]
    print('Wedge phase: meeting values, two-step states (all, useful) and products against W N, third steps '
          'and the two-phase value against W^2 N', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        detail = collections.Counter()
        size, held = hybrid_value(rels, 4 * w, detail=detail)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        wn, wwn = w * n, w * w * n
        print(f'[{step}/{len(rows)} done] {label:<16} W {w} N {n:>7} | meeting {detail["meeting"] / wn:6.3f} '
              f'two-step {detail["two-step"] / wn:6.3f} useful {detail["useful"] / wn:6.3f} '
              f'products {detail["products"] / wn:6.3f} WN | third {detail["third"] / wwn:6.3f} '
              f'two-phase {size / wwn:6.3f} W^2N', flush=True)


def rest_score(genome, m):
    rels = build(genome, m)
    sums, n, w = thin_start_classes(rels)
    return sums['rest'] / (w * w * n), n, w


def part_rsearch(m, rounds, widths):
    """At each width, hill-climb over random staircase unions with short runs
    on Theorem M's rest class against W^2 N, then regrow the best at 2m and
    4m beside the fat-thin and two-phase values: a rest class growing with
    w or N would carry fat-thin, and the two-phase value's fat-thin phase,
    above w^2 where runs are short."""
    for w in widths:
        rng = random.Random(151 + w)
        genome = {(i, c): short_gene(rng) for i in range(6) for c in range(w)}
        best, n, wm = rest_score(genome, m)
        print(f'Rest-class search at width {w}, m = {m}: start {best:.4f} W^2N (N {n}, W {wm})', flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = short_gene(rng)
            s, n, wm = rest_score(trial, m)
            if s > best:
                best, genome = s, trial
            print(f'[{step}/{rounds} rounds] w {w} trial {s:.4f} best rest/(W^2 N) {best:.4f} '
                  f'(last N {n}, W {wm})', flush=True)
        print(f'Best at width {w}, regrown:', flush=True)
        for mm in (m, 2 * m, 4 * m):
            rels = build(genome, mm)
            sums, n, wm = thin_start_classes(rels)
            fat, held = fat_thin_value(rels)
            two, two_held = hybrid_value(rels, 4 * wm)
            if (held, two_held) != (cycle_count(rels),) * 2:
                raise AssertionError(f'w={w} m={mm}: wrong hexagon count')
            ww = wm * wm * n
            print(f'  m {mm:>5} N {n:>7} W {wm} | rest {sums["rest"] / ww:7.4f} fat-thin {fat / ww:6.3f} '
                  f'two-phase {two / ww:6.3f} W^2N', flush=True)


def pooled_casec_instance(w, k=None):
    """Case (c) by design: k = w^2 rest starts x5_i, each with s = 2w + 1 holders h_(i, a); holder
    h_(i, a) steps fat to a first step of its own (and a dead end beside it) and on to the shared
    two-step value y2_a, every y2_a joins the w meeting values, every meeting value joins every
    x4_i, and x4_i is thin to x5_i. The holders are ordered in blocks of w rows, by a and then by i
    within a block (Lemma G's order), so R1 and R5 have width w; R2 and R3 are complete with w on
    one side. Each pair (z_l, x5_i) is reached by its 2w + 1 holders through distinct two-step
    values: w k (2w + 1) case (c) pairs."""
    k = w * w if k is None else k
    s = 2 * w + 1
    order = sorted(((i // w, a, i % w), i, a) for i in range(k) for a in range(s))
    rels = [set() for _ in range(6)]
    for p, (_key, i, a) in enumerate(order):
        rels[0].update(((p, 2 * p), (p, 2 * p + 1)))
        rels[1].add((2 * p, a))
        rels[5].add((i, p))
    rels[2].update((a, z) for a in range(s) for z in range(w))
    rels[3].update((z, i) for z in range(w) for i in range(k))
    rels[4].update((i, i) for i in range(k))
    return rels


def pooled_casec_cover(w, rels):
    """R5's cover by rest start for pooled_casec_instance: chain c holds the holders of the rest
    starts i with i mod w = c, one rest start per block, so each rest start's holders share a
    chain; the other relations keep the greedy cover."""
    return [None] * 5 + [[sorted(t for t in rels[5] if t[0] % w == c) for c in range(w)]]


def part_casec(widths):
    """pooled_casec_instance at each width: the six widths, N, and under the greedy cover and the
    cover by rest start, the case (c) pairs against W N and the start-keyed R part's three classes
    against W^2 N."""
    print('Pooled case (c) family: widths, case (c) pairs against W N, start-keyed R part by class '
          'against W^2 N', flush=True)
    for step, w in enumerate(widths, 1):
        rels = pooled_casec_instance(w)
        n = sum(len(r) for r in rels)
        widths_found = [dilworth_width(r) for r in rels]
        cells = []
        for label, covers in (('greedy cover', None), ('cover by rest start', pooled_casec_cover(w, rels))):
            separated = set()
            small, shared, distinct, wm = start_share_split(rels, separated_pairs=separated, covers=covers)
            ww = wm * wm * n
            cells.append(f'{label}: case (c) pairs {len(separated)} = {len(separated) / (wm * n):.4f} W N, '
                         f'R part at most 2W {small / ww:.4f}, shared {shared / ww:.4f}, case (c) '
                         f'{distinct / ww:.4f} W^2N')
        print(f'[{step}/{len(widths)} done] w {w} widths {widths_found} N {n} | ' + '; '.join(cells), flush=True)


def band_casec_instance(w, blocks, sigma, b, periods, n, indeg=None):
    """Case (c) through a band in R2: meeting value z_j joins the K = indeg (2w + 1 by default)
    consecutive two-step values from floor(j (K - w) / (w - 1)), so R2 has width at most w. A class
    is a window of
    periods * K positions and a color, the position mod K. m = blocks * b rest starts each own every
    two-step value through one holder per class; the holders of a class from the sigma rest starts
    of one group share its first step, which joins every two-step value of the class (R1 has width
    periods). Holders are ordered by block, class, rest start: R5 has width b and R0 a cover of
    blocks * sigma / 2 chains, each taking a first step's holders in pairs, the lower stepping to a
    dead end before it and the upper to one after it, so every holder's first tuple is fat. Every
    meeting value joins the blocks x4 values, x4_beta thin to the b rest starts of block beta.
    Returns the relations and the cover of R0, R4 and R5 the design uses (None elsewhere)."""
    if b % sigma or sigma % 2:
        raise ValueError('b must be a multiple of sigma, and sigma even')
    k_width = indeg or 2 * w + 1
    starts = [(j * (k_width - w)) // (w - 1) for j in range(n)]
    length = starts[-1] + k_width
    classes = sorted({(y // (periods * k_width), y % k_width) for y in range(length)})
    class_of = {c: i for i, c in enumerate(classes)}
    members = collections.defaultdict(list)
    for y in range(length):
        members[class_of[(y // (periods * k_width), y % k_width)]].append(y)
    m = blocks * b
    groups = m // sigma
    holder = {(k, ci): p for p, (_key, k, ci) in
              enumerate(sorted(((k // b, ci, k), k, ci) for k in range(m) for ci in range(len(classes))))}
    step = {key: p for p, key in enumerate(sorted((ci, g, slot) for ci in range(len(classes))
                                                  for g in range(groups) for slot in range(3)))}
    rels = [set() for _ in range(6)]
    cover0, cover4, cover5 = (collections.defaultdict(set) for _ in range(3))
    for (k, ci), h in holder.items():
        g, r = k // sigma, k % sigma
        for t in ((h, step[(ci, g, 1)]), (h, step[(ci, g, 0 if r % 2 == 0 else 2)])):
            rels[0].add(t)
            cover0[(k // b, r // 2)].add(t)
        rels[5].add((k, h))
        cover5[k % b].add((k, h))
    for ci in range(len(classes)):
        for g in range(groups):
            rels[1].update((step[(ci, g, 1)], y) for y in members[ci])
    for j, s in enumerate(starts):
        rels[2].update((y, j) for y in range(s, s + k_width))
        rels[3].update((j, beta) for beta in range(blocks))
    for beta in range(blocks):
        for c in range(b):
            rels[4].add((beta, beta * b + c))
            cover4[c].add((beta, beta * b + c))
    return rels, [list(cover0.values()), None, None, None, list(cover4.values()), list(cover5.values())]


def check_chain_cover(rel, cover):
    """Raises unless cover partitions rel into chains of the product order."""
    seen = set()
    for chain in map(set, cover):
        pts = sorted(chain)
        for (a, x), (c, y) in zip(pts, pts[1:]):
            if a > c or x > y:
                raise AssertionError(f'not a chain: {(a, x)} then {(c, y)}')
        if seen & chain:
            raise AssertionError('a tuple lies in two chains')
        seen |= chain
    if seen != rel:
        raise AssertionError('the cover misses tuples')


def part_cband(configs):
    """band_casec_instance for each (w, blocks, sigma, b, periods, n): the six widths, the chains of
    the design's covers, N, and under the greedy cover and the design's cover the case (c) pairs
    against W N and the start-keyed R part's three classes against W^2 N; then every value of
    routed_value against W^2 N, which must hold the instance's hexagons."""
    print('Band case (c) family: case (c) pairs against W N, start-keyed R part by class against W^2 N, '
          'every value against W^2 N', flush=True)
    for step, cfg in enumerate(configs, 1):
        start = time.time()
        rels, design = band_casec_instance(*cfg)
        for rel, cover in zip(rels, design):
            if cover is not None:
                check_chain_cover(rel, cover)
        n = sum(len(r) for r in rels)
        cells = []
        for label, covers in (('greedy cover', None), ("design's cover", design)):
            separated, owned = set(), set()
            small, shared, distinct, wm = start_share_split(rels, separated_pairs=separated, covers=covers,
                                                            owned=owned)
            ww = wm * wm * n
            cells.append(f'{label}: case (c) pairs {len(separated) / (wm * n):.4f} W N, pairs (y2, x5) '
                         f'{len(owned) / (wm * n):.4f} W N, R part at most 2W {small / ww:.4f}, shared '
                         f'{shared / ww:.4f}, case (c) {distinct / ww:.4f} W^2N')
        size, held, name, sizes = routed_value(rels)
        if held != cycle_count(rels):
            raise AssertionError(f'{cfg}: the values hold {held} hexagons')
        ww = wm * wm * n
        print(f'[{step}/{len(configs)} done] {cfg} widths {[dilworth_width(r) for r in rels]} chains '
              f'{[len(c) if c else None for c in design]} N {n} | ' + '; '.join(cells) +
              f' | cheapest {name} {size / ww:.3f}, start-keyed {sizes["start-keyed"] / ww:.3f}, dearest '
              f'{max(sizes.values()) / ww:.3f} W^2N | {time.time() - start:.1f}s', flush=True)


def clone_casec_instance(w, bases, clones, periods, n):
    """The band of band_casec_instance with `bases` bases of `clones` rest starts each, every clone
    holding all its base's holders (one per class), and one first step per class shared by every
    base. Holders are ordered by base, then class, so R5 has width clones and R0 a cover of `bases`
    chains, one per base, each holder fat through a dead end after its first step. Every meeting
    value reaches every rest start through x4 values thin to w rest starts each. Returns the
    relations and the cover of R0, R4 and R5 the design uses (None elsewhere)."""
    k_width = 2 * w + 1
    starts = [(j * (w + 1)) // (w - 1) for j in range(n)]
    length = starts[-1] + k_width
    classes = sorted({(y // (periods * k_width), y % k_width) for y in range(length)})
    class_of = {c: i for i, c in enumerate(classes)}
    rels = [set() for _ in range(6)]
    cover0, cover4, cover5 = (collections.defaultdict(set) for _ in range(3))
    for beta in range(bases):
        for ci in range(len(classes)):
            h = beta * len(classes) + ci
            for t in ((h, 2 * ci), (h, 2 * ci + 1)):
                rels[0].add(t)
                cover0[beta].add(t)
            for c in range(clones):
                rels[5].add((beta * clones + c, h))
                cover5[c].add((beta * clones + c, h))
    for y in range(length):
        rels[1].add((2 * class_of[(y // (periods * k_width), y % k_width)], y))
    for j, s in enumerate(starts):
        rels[2].update((y, j) for y in range(s, s + k_width))
    m = bases * clones
    for j in range(n):
        rels[3].update((j, s) for s in range((m + w - 1) // w))
    for x5 in range(m):
        rels[4].add((x5 // w, x5))
        cover4[x5 % w].add((x5 // w, x5))
    return rels, [list(cover0.values()), None, None, None, list(cover4.values()), list(cover5.values())]


def max_matching(edges):
    """The size of a largest matching in the bipartite graph of the (left, right) edges, by Hopcroft
    and Karp."""
    adj = collections.defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
    match_l, match_r = {}, {}
    while True:
        dist = {u: 0 for u in adj if u not in match_l}
        queue = collections.deque(dist)
        found = False
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                owner = match_r.get(v)
                if owner is None:
                    found = True
                elif owner not in dist:
                    dist[owner] = dist[u] + 1
                    queue.append(owner)
        if not found:
            return len(match_l)
        cursor = {u: 0 for u in dist}
        for root in [u for u, d in dist.items() if d == 0]:
            stack, path = [root], []
            while stack:
                u = stack[-1]
                pushed = False
                while cursor[u] < len(adj[u]):
                    v = adj[u][cursor[u]]
                    cursor[u] += 1
                    owner = match_r.get(v)
                    if owner is None:
                        path.append((u, v))
                        for a, b in path:
                            match_l[a] = b
                            match_r[b] = a
                        stack = []
                        pushed = True
                        break
                    if dist.get(owner) == dist[u] + 1 and cursor.get(owner, 0) < len(adj[owner]):
                        path.append((u, v))
                        stack.append(owner)
                        pushed = True
                        break
                if not pushed:
                    stack.pop()
                    dist[u] = -1
                    if path:
                        path.pop()


def part_cmatch(specs):
    """Case (c) on the built families, each spec 'pooled:w', 'band:w,B,sigma,b,P,n[,indeg]' or
    'clone:w,bases,clones,P,n' under the design's cover: the case (c) pairs (h, z) and pairs (y2, x5)
    against W N, the largest matching of triples with distinct (h, z) and distinct (y2, x5) against
    W N, the heavy separated pairs P_c against W N, and the triples, start-keying's case (c) R part,
    against W^2 N beside the cover bound 2 W |P_c| + W nu of triples_le_cover."""
    print('Case (c) matchings: pairs, (y2, x5) pairs and largest matching against W N, triples against '
          'W^2 N', flush=True)
    for step, spec in enumerate(specs, 1):
        start = time.time()
        kind, _sep, args = spec.partition(':')
        params = tuple(int(a) for a in args.split(','))
        if kind == 'pooled':
            rels = pooled_casec_instance(params[0])
            covers = pooled_casec_cover(params[0], rels)
        elif kind == 'band':
            rels, covers = band_casec_instance(*params)
        elif kind == 'clone':
            rels, covers = clone_casec_instance(*params)
        else:
            raise ValueError(f'unknown family {kind}')
        for rel, cover in zip(rels, covers):
            if cover is not None:
                check_chain_cover(rel, cover)
        n = sum(len(r) for r in rels)
        separated, owned, triples = set(), set(), []
        _small, _shared, distinct, wm = start_share_split(rels, separated_pairs=separated, covers=covers,
                                                          owned=owned, triples=triples)
        nu = max_matching(((v, z), (y2, x5)) for v, z, x5, y2 in triples)
        pc = len({(z, x5) for _v, z, x5, _y2 in triples})
        wn, ww = wm * n, wm * wm * n
        print(f'[{step}/{len(specs)} done] {spec} widths {[dilworth_width(r) for r in rels]} N {n} | pairs '
              f'{len(separated) / wn:.4f}, (y2, x5) pairs {len(owned) / wn:.4f}, matching {nu / wn:.4f}, P_c '
              f'{pc / wn:.4f} W N | triples {distinct / ww:.4f}, cover bound {(2 * wm * pc + wm * nu) / ww:.4f} '
              f'W^2N | {time.time() - start:.1f}s', flush=True)


def part_pairmin(include_route=True):
    """The rest class keyed pair by pair: over the six querying domains, the sum over pairs (z, x5)
    joined through an x4 thin at x4 of the holders of x5 reaching z (start-keying's R entries), of
    the two-step values into z they reach it through (opposite-rest's first B entries), and of the
    smaller of the two, against W^2 N, beside the route's cheapest value."""
    rows = list(cases((2, 3)))
    rows += [(f'band w={w}', lambda w=w, cfg=cfg: band_casec_instance(*cfg)[0])
             for w, cfg in ((4, (4, 4, 2, 4, 4, 240)), (8, (8, 4, 4, 8, 8, 240)))]
    rows += [(f'clone w={w}', lambda w=w: clone_casec_instance(w, w, w, w, 240)[0]) for w in (4, 8)]
    print('Rest class keyed per pair (six querying domains): start-keyed R entries, opposite-rest first '
          'B entries, and the smaller per pair, against W^2 N', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        start = time.time()
        rels = make()
        n = sum(len(r) for r in rels)
        sum_h = sum_y = sum_min = sum_ver = 0
        wm = 1
        for turn in range(6):
            costs = []
            wm = start_share_split(rels[turn:] + rels[:turn], pair_costs=costs)[3]
            sum_h += sum(h for h, _y, _s in costs)
            sum_y += sum(y for _h, y, _s in costs)
            sum_min += sum(min(h, y) for h, y, _s in costs)
            sum_ver += sum(min(h, y * (1 + s)) for h, y, s in costs)
        ww = wm * wm * n
        cell = ''
        if include_route:
            size, _held, name, _sizes = routed_value(rels)
            cell = f' | cheapest value {name} {size / ww:.3f}'
        print(f'[{step}/{len(rows)} done] {label:<22} W {wm} N {n:>7} | start {sum_h / ww:.3f}, opposite '
              f'{sum_y / ww:.3f}, per pair {sum_min / ww:.3f}, per pair with versions {sum_ver / ww:.3f} '
              f'W^2N{cell} | {time.time() - start:.1f}s', flush=True)


def pair_keying(rels, death=False):
    """The per-pair keying of the backward rest class: for each querying domain i and each pair
    (z, x5) joined through an x4 thin at x4, opposite-rest when its first B entries times one plus
    the x4 whose tuple from z is fat at x4 are fewer than the holders, start-keying otherwise;
    keyed ('b', z's domain, z, x5) as keyed_join looks them up. With death, the opposite pairs'
    B nodes are kept as death-ordered lists (death_b)."""
    from multi_base_hexagon_startkey import PairKeying
    keying = PairKeying()
    keying.death = death
    for turn in range(6):
        keys = {}
        start_share_split(rels[turn:] + rels[:turn], pair_keys=keys)
        for (z, x5), (h, y, s) in keys.items():
            if y * (1 + s) < h:
                keying[('b', (turn + 3) % 6, z, x5)] = 'opposite'
        back = [{(b, a) for a, b in rels[(turn - k) % 6]} for k in range(1, 7)]
        keys = {}
        start_share_split(back, pair_keys=keys)
        for (z, y1), (h, y, s) in keys.items():
            if y * (1 + s) < h:
                keying[('f', (turn + 3) % 6, z, y1)] = 'opposite'
    return keying


def part_perpair(rows_kind='fixed'):
    """The start-keyed value keyed pair by pair on its rest class (pair_keying): the hexagons it
    holds checked against the instance, and its size against W^2 N, with B kept as flat contents
    and as death-ordered lists (death_b, its list nodes and B unions also shown alone), beside the
    pure start-keyed value and the route's cheapest. rows_kind 'fixed' runs the route's families
    and the case (c) bands and clones; 'refuting' the families that refute single keyings (R8's
    subsets, R9's clusters, the closers, R16's shift lattice) at rising w; 'shift' R16's shift
    lattice along both axes, w = 3 to 6 at n = 256 and n = 128 to 1024 at w = 4, without the
    route."""
    from multi_base_hexagon_startkey import closers_instance, cluster_instance, subsets_instance
    if rows_kind == 'refuting':
        rows = [(f'subsets w={w}', lambda w=w: subsets_instance(w)) for w in (2, 3, 4, 5)]
        rows += [(f'cluster w={w}', lambda w=w: cluster_instance(w)) for w in (3, 4, 5)]
        rows += [(f'closers w={w}', lambda w=w: closers_instance(w)) for w in (2, 3, 4)]
        rows += [(f'shift lattice w={w}', lambda w=w: shift_lattice(w, 256)) for w in (4, 5)]
    elif rows_kind == 'shift':
        rows = [(f'shift w={w} n=256', lambda w=w: shift_lattice(w, 256)) for w in (3, 4, 5, 6)]
        rows += [(f'shift w=4 n={n}', lambda n=n: shift_lattice(4, n)) for n in (128, 512, 1024)]
    else:
        rows = list(cases((2, 3)))
        rows += [(f'band w={w}', lambda cfg=cfg: band_casec_instance(*cfg)[0])
                 for w, cfg in ((4, (4, 4, 2, 4, 4, 240)), (8, (8, 4, 4, 8, 8, 240)))]
        rows += [(f'clone w={w}', lambda w=w: clone_casec_instance(w, w, w, w, 240)[0]) for w in (4, 8)]
    print('Start-keyed value keyed per pair on its rest class, B flat and death-ordered, against W^2 N',
          flush=True)
    list_kinds = {tag + kind for tag in 'bf' for kind in ('Bpre', 'Bpt', 'Bpf', 'Bs')}
    for step, (label, make) in enumerate(rows, 1):
        start = time.time()
        rels = make()
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        hexagons = cycle_count(rels)
        keying = pair_keying(rels)
        size, held = startkey_value(rels, mode=keying)
        if held != hexagons:
            raise AssertionError(f'{label}: per-pair value holds {held}, instance has {hexagons}')
        keying.death = True
        parts = {}
        dsize, dheld = startkey_value(rels, parts=parts, mode=keying)
        if dheld != hexagons:
            raise AssertionError(f'{label}: death-ordered value holds {dheld}, instance has {hexagons}')
        kinds = parts['kinds']
        lists = sum(c for k, c in kinds.items() if k in list_kinds)
        unions = kinds.get('bBu', 0) + kinds.get('fBu', 0)
        plain, _held = startkey_value(rels)
        ww = wm * wm * n
        cell = ''
        if rows_kind != 'shift':
            best, _bheld, name, _sizes = routed_value(rels)
            cell = f', cheapest {name} {best / ww:.3f}'
        print(f'[{step}/{len(rows)} done] {label:<22} W {wm} N {n:>7} | per pair {size / ww:.3f}, death-ordered '
              f'{dsize / ww:.3f} (lists {lists / ww:.3f}, unions {unions / ww:.3f}), start-keyed '
              f'{plain / ww:.3f}{cell} W^2N, {len(keying)} pairs opposite | {time.time() - start:.1f}s',
              flush=True)


def separated_score(genome, m):
    """The (holder, meeting value) pairs in case (c) heavy pairs against W N, largest over the six
    querying domains, beside N and W."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    best, wm = 0, 1
    for turn in range(6):
        separated = set()
        wm = start_share_split(rels[turn:] + rels[:turn], separated_pairs=separated)[3]
        best = max(best, len(separated))
    return best / (wm * n), n, wm


def part_qsearch(m, rounds, widths):
    """At each width, hill-climb over random staircase unions with short runs and hubs on the
    (holder, meeting value) pairs that lie in heavy pairs reached through pairwise distinct
    two-step values (case (c)), against W N, then regrow the best at 2m and 4m. Start-keying in
    case (c) is O(w^2 N) once these are O(w N); a trial no worse than the best is kept, so a
    flat start still moves."""
    for w in widths:
        rng = random.Random(173 + w)
        genome = {(i, c): short_gene(rng) for i in range(6) for c in range(w)}
        best, n, wm = separated_score(genome, m)
        print(f'Case (c) pair search at width {w}, m = {m}: start {best:.4f} W N (N {n}, W {wm})', flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = short_gene(rng)
            s, n, wm = separated_score(trial, m)
            if s >= best:
                best, genome = s, trial
            print(f'[{step}/{rounds} rounds] w {w} trial {s:.4f} best case (c) pairs/(W N) {best:.4f} '
                  f'(last N {n}, W {wm})', flush=True)
        print(f'Best at width {w}, regrown:', flush=True)
        for mm in (m, 2 * m, 4 * m):
            s, n, wm = separated_score(genome, mm)
            print(f'  m {mm:>5} N {n:>7} W {wm} | case (c) pairs {s:7.4f} W N', flush=True)


def wedge_score(genome, m):
    """The wedge phase's useful two-step states plus products, against W N."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    detail = collections.Counter()
    hybrid_value(rels, 4 * w, detail=detail)
    return (detail['useful'] + detail['products']) / (w * n), n, w


def part_usearch(m, rounds, widths):
    """At each width, hill-climb over random staircase unions with hubs on
    the wedge phase's useful two-step states plus products against W N, the
    sums Theorem K's reduction needs O(w N); then regrow the best at 2m and
    4m with each sum and the third steps shown."""
    for w in widths:
        rng = random.Random(173 + w)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        best, n, wm = wedge_score(genome, m)
        print(f'Wedge-sum search at width {w}, m = {m}: start {best:.4f} W N (N {n}, W {wm})', flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
            s, n, wm = wedge_score(trial, m)
            if s > best:
                best, genome = s, trial
            print(f'[{step}/{rounds} rounds] w {w} trial {s:.4f} best (useful + products)/(W N) {best:.4f} '
                  f'(last N {n}, W {wm})', flush=True)
        print(f'Best at width {w}, regrown:', flush=True)
        for mm in (m, 2 * m, 4 * m):
            rels = build(genome, mm)
            n = sum(len(r) for r in rels)
            wm = max(dilworth_width(r) for r in rels)
            detail = collections.Counter()
            size, held = hybrid_value(rels, 4 * wm, detail=detail)
            if held != cycle_count(rels):
                raise AssertionError(f'w={w} m={mm}: wrong hexagon count')
            wn = wm * n
            print(f'  m {mm:>5} N {n:>7} W {wm} | useful {detail["useful"] / wn:6.3f} products '
                  f'{detail["products"] / wn:6.3f} WN | third {detail["third"] / (wm * wn):6.3f} two-phase '
                  f'{size / (wm * wn):6.3f} W^2N', flush=True)


def part_wtrend(m, rounds, widths):
    """Whether the best two-phase size against W^2 N grows with w: at each
    width, hill-climb over random staircase unions on it at size m, then
    give the best instance every value (fat-thin, two-phase, opposite,
    joint) and the cheapest, at m and at 2m."""
    for w in widths:
        rng = random.Random(191 + w)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        best, n, wm, held = two_phase_score(genome, m)
        print(f'Two-phase trend search at width {w}, m = {m}: start {best:.3f} (N {n}, W {wm})', flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
            s, n, wm, held = two_phase_score(trial, m)
            if s > best:
                best, genome = s, trial
            print(f'[{step}/{rounds} rounds] w {w} trial {s:.3f} best two-phase/(W^2 N) {best:.3f} '
                  f'(last N {n}, W {wm})', flush=True)
        for mm in (m, 2 * m):
            rels = build(genome, mm)
            n = sum(len(r) for r in rels)
            wm = max(dilworth_width(r) for r in rels)
            _size, held, name, sizes = routed_value(rels)
            if held != cycle_count(rels):
                raise AssertionError(f'w={w} m={mm}: wrong hexagon count')
            ww = wm * wm * n
            cells = ' '.join(f'{k} {v / ww:6.3f}' for k, v in sorted(sizes.items()))
            print(f'  best at w {w}, m {mm:>5} N {n:>7} W {wm} | {cells} | cheapest {name} '
                  f'{min(sizes.values()) / ww:6.3f} W^2N', flush=True)


def routed_score(genome, m):
    """The cheapest of the four values against W^2 N, and every value."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    size, _held, name, sizes = routed_value(rels)
    return size / (w * w * n), n, w, name, sizes


def part_csearch(m, rounds, widths):
    """The w^2 law's direct test on our values: at each width, hill-climb
    over random staircase unions on the cheapest of fat-thin, two-phase,
    opposite-pair and joint against W^2 N, then regrow the best at 2m. A
    cheapest value that rises with w or N would count against the law for
    every value built here."""
    for w in widths:
        rng = random.Random(211 + w)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        best, n, wm, name, _sizes = routed_score(genome, m)
        print(f'Cheapest-value search at width {w}, m = {m}: start {best:.3f} ({name}, N {n}, W {wm})', flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
            s, n, wm, name, _sizes = routed_score(trial, m)
            if s > best:
                best, genome = s, trial
            print(f'[{step}/{rounds} rounds] w {w} trial {s:.3f} ({name}) best cheapest/(W^2 N) {best:.3f} '
                  f'(last N {n}, W {wm})', flush=True)
        for mm in (m, 2 * m):
            rels = build(genome, mm)
            n = sum(len(r) for r in rels)
            wm = max(dilworth_width(r) for r in rels)
            size, held, name, sizes = routed_value(rels)
            if held != cycle_count(rels):
                raise AssertionError(f'w={w} m={mm}: wrong hexagon count')
            ww = wm * wm * n
            cells = ' '.join(f'{k} {v / ww:6.3f}' for k, v in sorted(sizes.items()))
            print(f'  best at w {w}, m {mm:>5} N {n:>7} W {wm} | {cells} | cheapest {name} {size / ww:6.3f} W^2N',
                  flush=True)


def part_tscan():
    """The structured families' parameters scanned on the cheapest value:
    the tight family over its alphas, block length and private hexagons
    (none, w, 4 (w + 1), w^3 / 2, the default lift), and the short family
    over its groups, each with all five values and the cheapest of them."""
    rows = []
    for w in (3, 4):
        for alphas in (w ** 3, 2 * w ** 3):
            for run in (w ** 3, 2 * w ** 3):
                for private in (0, w, 4 * (w + 1), w ** 3 // 2, None):
                    rows.append((f'tight w={w} M={alphas} L={run} P={private}',
                                 lambda w=w, a=alphas, r=run, p=private: tight_instance(w, a, r, p)))
    rows += [(f'tight w=5 P={p}', lambda p=p: tight_instance(5, private=p)) for p in (0, 24, None)]
    rows += [(f'short w={w} groups={g}', lambda w=w, g=g: short_instance(w, g)) for w in (3, 4, 5) for g in (2, 4)]
    print('Structured families scanned on the cheapest of five values, size / (W^2 N)', flush=True)
    worst = 0.0
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        _size, held, _name, sizes = routed_value(rels)
        key, key_held = startkey_value(rels)
        if (held, key_held) != (cycle_count(rels),) * 2:
            raise AssertionError(f'{label}: wrong hexagon count')
        sizes['start-keyed'] = key
        name = min(sizes, key=sizes.get)
        ww = w * w * n
        worst = max(worst, sizes[name] / ww)
        cells = ' '.join(f'{k} {v / ww:6.3f}' for k, v in sorted(sizes.items()))
        print(f'[{step}/{len(rows)} done] {label:<30} W {w} N {n:>7} | {cells} | cheapest {name} '
              f'{sizes[name] / ww:6.3f} (worst so far {worst:6.3f})', flush=True)


def part_wbands():
    """Where the wedge phase's two sums sit by local degree: useful two-step
    states and products of the high wedges, per band of the wedge's local
    degree in multiples of the threshold 4W, against W N, on the families
    and on random staircase unions with hubs at m = 200."""
    rows = [(label, make) for label, make in cases((2, 3, 4, 5)) if not label.startswith('band')]
    for w in (3, 4, 5):
        for seed in (1, 2):
            rng = random.Random(1000 * w + seed)
            genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
            rows.append((f'random w={w} s={seed}', lambda g=genome: build(g, 200)))
    print('Wedge-phase sums by local-degree band (multiples of 4W), against W N', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        detail = collections.Counter()
        _size, held = hybrid_value(rels, 4 * w, detail=detail)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        cells = ' '.join(f'{b}:{detail[("useful", b)] / (w * n):.3f}/{detail[("products", b)] / (w * n):.3f}'
                         for b in range(1, 9) if detail[('useful', b)] or detail[('products', b)])
        print(f'[{step}/{len(rows)} done] {label:<16} W {w} N {n:>7} | useful/products by band {cells or "none"}',
              flush=True)


def part_thresholds():
    """The two-phase value at wedge thresholds 4W, 8W, 16W and 32W, against
    W^2 N, on the families and on random staircase unions with hubs at
    m = 200: a larger threshold hands the near-threshold wedges to the
    fat-thin phase."""
    rows = [(label, make) for label, make in cases((2, 3, 4, 5)) if not label.startswith('band')]
    for w in (3, 4, 5):
        for seed in (1, 2):
            rng = random.Random(1000 * w + seed)
            genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
            rows.append((f'random w={w} s={seed}', lambda g=genome: build(g, 200)))
    print('Two-phase value by wedge threshold, size / (W^2 N)', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        want = cycle_count(rels)
        cells = []
        for mult in (4, 8, 16, 32):
            size, held = hybrid_value(rels, mult * w)
            if held != want:
                raise AssertionError(f'{label} T={mult}W: wrong hexagon count')
            cells.append(f'{mult}W {size / (w * w * n):6.3f}')
        print(f'[{step}/{len(rows)} done] {label:<16} W {w} N {n:>7} | ' + ' '.join(cells), flush=True)


def part_wcost():
    """Each high wedge's product size against W times its local degree L,
    by band of L in multiples of the threshold 4W: the sum over the band's
    wedges of size over W L, and the largest single ratio. A band whose
    wedges cost O(W L) each is O(w^2 N) in all, since the local degrees of
    the high wedges sum to at most 2 w N."""
    rows = [(label, make) for label, make in cases((2, 3, 4, 5)) if not label.startswith('band')]
    for w in (3, 4, 5):
        for seed in (1, 2):
            rng = random.Random(1000 * w + seed)
            genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
            rows.append((f'random w={w} s={seed}', lambda g=genome: build(g, 200)))
    print('High-wedge product size against W L, by band of L (multiples of 4W): sum ratio / largest', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        stats = []
        _size, held = hybrid_value(rels, 4 * w, wedge_stats=stats)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        by_band = collections.defaultdict(lambda: [0, 0, 0.0])
        for local, s in stats:
            slot = by_band[min(local // (4 * w), 8)]
            slot[0] += s
            slot[1] += w * local
            slot[2] = max(slot[2], s / (w * local))
        cells = ' '.join(f'{b}:{t[0] / t[1]:.2f}/{t[2]:.1f}' for b, t in sorted(by_band.items()))
        print(f'[{step}/{len(rows)} done] {label:<16} W {w} N {n:>7} | {cells or "no high wedge"}', flush=True)


def part_wuseful(paths=()):
    """Each high wedge's useful two-step states against its local degree
    L: their sum over the sum of L, by band of L in multiples of 4W, and
    the largest single ratio, on the families, random staircase unions,
    random chain unions over 512 values, O1's scaled recipe over 400
    values, the cluster family and saved search genomes at m = 200. A
    bound of c L per wedge makes them O(c w N), since the high wedges'
    local degrees sum to at most 2 w N."""
    from multi_base_hexagon_startkey import cluster_instance
    rows = [(label, make) for label, make in cases((2, 3, 4, 5)) if not label.startswith('band')]
    for w in (3, 4, 5):
        rng = random.Random(1000 * w + 1)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        rows.append((f'random w={w}', lambda g=genome: build(g, 200)))
    rows += [(f'chains512 w={w}', lambda w=w: chain_rels(random.Random(7919 * w + 512), 512, w)) for w in (4, 6, 8)]
    for w in (8, 12, 16):
        rng = random.Random(31 * w + 400)
        genome = {(i, c): (rng.randrange(10 ** 9), 1.0, 0.05, 0.1 * w / 4) for i in range(6) for c in range(w)}
        rows.append((f'recipe w={w}', lambda g=genome: build(g, 400)))
    rows += [(f'cluster w={w}', lambda w=w: cluster_instance(w)) for w in (4, 5)]
    for path in paths:
        with open(path, encoding='utf-8') as src:
            genome = {(i, c): (seed, run, hub_p, hub_frac) for i, c, seed, run, hub_p, hub_frac in json.load(src)}
        rows.append((os.path.basename(path), lambda g=genome: build(g, 200)))
    print('High wedges: useful two-step states against L, by band of L (multiples of 4W): sum ratio / largest',
          flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        stats = []
        _size, held = hybrid_value(rels, 4 * w, detail=collections.Counter(), per_wedge=stats)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        by_band = collections.defaultdict(lambda: [0, 0, 0.0])
        for local, useful in stats:
            slot = by_band[min(local // (4 * w), 8)]
            slot[0] += useful
            slot[1] += local
            slot[2] = max(slot[2], useful / local)
        total_u, total_l = sum(u for _l, u in stats), sum(lo for lo, _u in stats)
        top = max((u / lo for lo, u in stats), default=0.0)
        cells = ' '.join(f'{b}:{t[0] / t[1]:.2f}/{t[2]:.1f}' for b, t in sorted(by_band.items()))
        print(f'[{step}/{len(rows)} done] {label:<16} W {w} N {n:>7} | useful/L {total_u / max(total_l, 1):.3f} '
              f'overall, largest {top:.2f}, sum of L {total_l / (w * n):.3f} W N | {cells or "no high wedge"}',
              flush=True)


def excess_score(genome, m):
    """O2's count, the start-keyed value's R entries beyond the first in
    its distinct U contents, against W^2 N."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    parts = {}
    startkey_value(rels, parts)
    return parts['extra_distinct'] / (w * w * n), n, w


def part_esearch(m, rounds, widths):
    """At each width, hill-climb over random staircase unions with hubs on
    O2's count against W^2 N, then regrow the best at 2m."""
    for w in widths:
        rng = random.Random(233 + w)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        best, n, wm = excess_score(genome, m)
        print(f'O2 search at width {w}, m = {m}: start {best:.4f} W^2N (N {n}, W {wm})', flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
            s, n, wm = excess_score(trial, m)
            if s > best:
                best, genome = s, trial
            print(f'[{step}/{rounds} rounds] w {w} trial {s:.4f} best excess/(W^2 N) {best:.4f} (last N {n}, W {wm})',
                  flush=True)
        for mm in (m, 2 * m):
            rels = build(genome, mm)
            n = sum(len(r) for r in rels)
            wm = max(dilworth_width(r) for r in rels)
            parts = {}
            size, held = startkey_value(rels, parts)
            if held != cycle_count(rels):
                raise AssertionError(f'w={w} m={mm}: wrong hexagon count')
            ww = wm * wm * n
            print(f'  best at w {w}, m {mm:>5} N {n:>7} W {wm} | excess in distinct U {parts["extra_distinct"] / ww:7.4f} '
                  f'per occurrence {parts["extra"] / ww:7.4f} | start-keyed {size / ww:6.3f} W^2N', flush=True)


def event_bound(rels, fixed_only=False, part=None):
    """O2's reduction bound, static: over each R5 chain c and each rest
    start x5 (a run of two or more values v in c, each with x5 as its only
    in-neighbour in c), (1 + changes of the other chains' starts inside the
    run's span of X0) times |Z(x5)|, Z(x5) the values z reaching x5 through
    some x4 whose tuple to x5 is thin at x4. Returns that sum and the sum of
    |Z(x5)| alone."""
    chains5 = chain_partition(rels[5])
    starts = []
    for c, chain in enumerate(chains5):
        by_x5 = collections.defaultdict(list)
        in_c = collections.Counter(v for _x5, v in chain)
        for x5, v in chain:
            by_x5[x5].append(v)
        for x5, vs in by_x5.items():
            if len(vs) >= 2 and all(in_c[v] == 1 for v in vs):
                starts.append((c, x5, min(vs), max(vs)))
    f = collections.defaultdict(dict)
    for c, x5, lo, hi in starts:
        f[c][(lo, hi)] = x5
    bounds = collections.defaultdict(list)
    for c, x5, lo, hi in starts:
        bounds[c].append(lo)
    out4_thin = collections.defaultdict(set)
    run4 = collections.Counter()
    chain_of4 = {}
    for e, chain in enumerate(chain_partition(rels[4])):
        for t in chain:
            chain_of4[t] = e
            run4[(t[0], e)] += 1
    for (x4, x5), e in chain_of4.items():
        if run4[(x4, e)] == 1:
            out4_thin[x5].add(x4)
    in3 = collections.defaultdict(set)
    if fixed_only or part:
        run3, out3 = collections.Counter(), collections.Counter()
        chain_of3 = {}
        for e, chain in enumerate(chain_partition(rels[3])):
            for t in chain:
                chain_of3[t] = e
                run3[(t[1], e)] += 1
                out3[(t[0], e)] += 1
        for (z, x4), e in chain_of3.items():
            fat_x4, thin_z = run3[(x4, e)] >= 2, out3[(z, e)] == 1
            keep = (not fat_x4) if fixed_only else (fat_x4 and (thin_z if part == 'f2' else not thin_z))
            if keep:
                in3[x4].add(z)
    else:
        for z, x4 in rels[3]:
            in3[x4].add(z)
    total, zsum = 0, 0
    for c, x5, lo, hi in starts:
        z_set = set()
        for x4 in out4_thin.get(x5, ()):
            z_set |= in3.get(x4, set())
        events = sum(1 for c2, los in bounds.items() if c2 != c for p in los if lo < p <= hi)
        total += (1 + events) * len(z_set)
        zsum += len(z_set)
    return total, zsum


def part_ebound():
    """O2's reduction bound on the families, the staggered closers and
    random instances: the sum against W^2 N and the sum of |Z| against W N."""
    from multi_base_hexagon_startkey import stagger_instance
    rows = [(label, make) for label, make in cases((2, 3, 4, 5)) if not label.startswith('band')]
    rows += [(f'stagger w={w} K={w * w}', lambda w=w: stagger_instance(w, w * w)) for w in (3, 4)]
    for w in (3, 4, 5):
        rng = random.Random(1000 * w + 1)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        rows.append((f'random w={w}', lambda g=genome: build(g, 200)))
    print("O2's reduction bound: sum (1 + events) |Z| against W^2 N, sum |Z| against W N", flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        total, zsum = event_bound(rels)
        _fixed_total, fixed_zsum = event_bound(rels, fixed_only=True)
        f1_total, _z1 = event_bound(rels, part='f1')
        f2_total, _z2 = event_bound(rels, part='f2')
        print(f'[{step}/{len(rows)} done] {label:<18} W {w} N {n:>7} | bound {total / (w * w * n):8.4f} W^2N, '
              f'sum Z {zsum / (w * n):7.4f} WN, fixed-part events {2 * fixed_zsum / (w * w * n):8.4f}, '
              f'F1 bound {f1_total / (w * w * n):8.4f}, F2 bound {f2_total / (w * w * n):8.4f} W^2N', flush=True)


def part_qcheck():
    """O2's F2 part keyed per predecessor, run: the distinct Q(x4, trace)
    contents against W^2 N, each x4's distinct traces against the segments
    its thin neighbours' fat runs cut X0 into, and the per-pair unions of Q
    references, beyond the first, per occurrence and in distinct contents,
    on the families, the closers, the staggered closers and random
    instances."""
    from multi_base_hexagon_startkey import closers_instance, new_q, stagger_instance
    rows = [(label, make) for label, make in cases((2, 3, 4, 5)) if not label.startswith('band')]
    rows += [(f'closers w={w}', lambda w=w: closers_instance(w)) for w in (2, 3, 4, 5)]
    rows += [(f'stagger w={w} K={k}', lambda w=w, k=k: stagger_instance(w, k)) for w in (3, 4) for k in (w, w * w)]
    for w in (3, 4, 5):
        rng = random.Random(1000 * w + 1)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        rows.append((f'random w={w}', lambda g=genome: build(g, 200)))
    print("O2's F2 part keyed per predecessor: Q contents, traces per x4, unions of Q references", flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts, q = {}, new_q()
        _size, held = startkey_value(rels, parts, q)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        t, ww, wn = q['tally'], w * w * n, w * n
        print(f'[{step}/{len(rows)} done] {label:<18} W {w} N {n:>7} | Q size {t["q_size"] / ww:7.4f} W^2N, '
              f'{len(q["nodes"]) / wn:7.4f} WN nodes | traces {t["traces"] / wn:7.4f} against segments '
              f'{t["segments"] / wn:7.4f} WN, {t["over"]} x4 over, worst {q["worst"]:5.2f} | union refs '
              f'{t["refs"] / ww:7.4f}, beyond one {t["extra"] / ww:7.4f} per pair, {t["extra_distinct"] / ww:7.4f} '
              f'distinct, {t["extra_distinct_z"] / ww:7.4f} with z, {t["multi"]} pairs with two or more | '
              f'start-keyed excess {parts["extra_distinct"] / ww:7.4f} W^2N', flush=True)


def part_orest():
    """The opposite-rest value against the start-keyed value and every
    routed value: each value's size, and the opposite-rest value's B and R
    nodes and rest entries beyond the first in distinct G contents, on the
    families, the closers, the staggered closers, R8's subset family, the
    cross family and random instances."""
    from multi_base_hexagon_startkey import closers_instance, cross_instance, stagger_instance, subsets_instance
    rows = [(label, make) for label, make in cases((2, 3, 4, 5)) if not label.startswith('band')]
    rows += [(f'closers w={w}', lambda w=w: closers_instance(w)) for w in (2, 3, 4, 5)]
    rows += [(f'stagger w={w} K={k}', lambda w=w, k=k: stagger_instance(w, k)) for w in (3, 4) for k in (w, w * w)]
    rows += [(f'subsets w={w}', lambda w=w: subsets_instance(w)) for w in (2, 3, 4, 5)]
    rows += [(f'cross w={w}', lambda w=w: cross_instance(w)) for w in (2, 3, 4)]
    for w in (3, 4, 5):
        rng = random.Random(1000 * w + 1)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        rows.append((f'random w={w}', lambda g=genome: build(g, 200)))
    print('Opposite-rest value against the start-keyed value and the routed values, size / (W^2 N)', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        key_parts, opp_parts = {}, {}
        key, key_held = startkey_value(rels, key_parts)
        opp, opp_held = startkey_value(rels, opp_parts, mode='opposite')
        _cheapest, routed_held, _name, sizes = routed_value(rels)
        if (key_held, opp_held, routed_held) != (cycle_count(rels),) * 3:
            raise AssertionError(f'{label}: wrong hexagon count')
        sizes['start-keyed'], sizes['opposite-rest'] = key, opp
        name = min(sizes, key=sizes.get)
        ww = w * w * n
        kinds = opp_parts['kinds']
        b_size = kinds.get('bB', 0) + kinds.get('fB', 0)
        r_size = kinds.get('bR', 0) + kinds.get('fR', 0)
        print(f'[{step}/{len(rows)} done] {label:<18} W {w} N {n:>7} | opposite-rest {opp / ww:6.3f} (B nodes '
              f'{b_size / ww:7.4f}, R nodes {r_size / ww:7.4f}, rest entries beyond one in distinct G '
              f'{opp_parts["extra_distinct"] / ww:7.4f}) start-keyed {key / ww:6.3f} (excess '
              f'{key_parts["extra_distinct"] / ww:7.4f}) | cheapest {name} {sizes[name] / ww:6.3f}', flush=True)


def pairs_score(genome, m):
    """O5's count, the opposite-rest value's pairs (two-step value, rest
    start) with a B node, against W N; also its B cost against W^2 N."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    parts = {}
    startkey_value(rels, parts, mode='opposite')
    kinds = parts['kinds']
    return parts['b_keys'] / (w * n), (kinds.get('bB', 0) + kinds.get('fB', 0)) / (w * w * n), n, w


def part_bsearch(m, rounds, widths):
    """At each width, hill-climb over random staircase unions with hubs on
    the opposite-rest value's pairs (y2, x5) against W N, then regrow the
    best at 2m."""
    for w in widths:
        rng = random.Random(4049 + w)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        best, cost, n, wm = pairs_score(genome, m)
        print(f'O5 search at width {w}, m = {m}: start {best:.4f} W N (B cost {cost:.4f} W^2N, N {n}, W {wm})',
              flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
            s, cost, n, wm = pairs_score(trial, m)
            if s > best:
                best, genome = s, trial
            print(f'[{step}/{rounds} rounds] w {w} trial {s:.4f} best pairs/(W N) {best:.4f} (B cost {cost:.4f} '
                  f'W^2N, last N {n}, W {wm})', flush=True)
        for mm in (m, 2 * m):
            s, cost, n, wm = pairs_score(genome, mm)
            print(f'  best at w {w}, m {mm:>5} N {n:>7} W {wm} | pairs {s:7.4f} W N | B cost {cost:7.4f} W^2N',
                  flush=True)


def single_score(genome, m):
    """O5's open quantity on build(genome, m): the opposite-rest value's
    single-value cuts in B contents reached through two or more R2 chains,
    with the whole open class, both against W^2 N, and N and W."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    parts = {}
    startkey_value(rels, parts, mode='opposite')
    ww = w * w * n
    return parts['b_open_in_single'] / ww, parts['b_open'] / ww, n, w


def third_score(genome, m):
    """The restated O1's term on build(genome, m): the wedge phase's third
    steps against W^2 N, with the two-phase value against W^2 N, and N
    and W."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    detail = collections.Counter()
    two, _held = hybrid_value(rels, 4 * w, detail=detail)
    ww = w * w * n
    return detail['third'] / ww, two / ww, n, w


def meeting_score(genome, m):
    """O1's remaining term on build(genome, m): the wedge phase's meeting
    states against W N, with its third steps against W^2 N, and N and W."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    detail = collections.Counter()
    hybrid_value(rels, 4 * w, detail=detail)
    return detail['meeting'] / (w * n), detail['third'] / (w * w * n), n, w


def phase_score(genome, m):
    """O3's quantity on build(genome, m): the two-phase value less its
    wedge phase, which is its fat-thin phase, against W^2 N, with the
    two-phase value against W^2 N, and N and W."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    parts = []
    two, _held = hybrid_value(rels, 4 * w, parts)
    ww = w * w * n
    return (two - parts[0][0]) / ww, two / ww, n, w


def rest_score(genome, m):
    """O3's and case (c)'s open quantity on build(genome, m): the
    start-keyed R part before hash-consing on (meeting value, rest start)
    pairs reached by more than 2W holders, largest over the six querying
    domains, against W^2 N, with the part on pairs reached by at most 2W
    holders, and N and W."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    high, low, w = 0, 0, 1
    for turn in range(6):
        small, shared, distinct, w = start_share_split(rels[turn:] + rels[:turn])
        high, low = max(high, shared + distinct), max(low, small)
    ww = w * w * n
    return high / ww, low / ww, n, w


def keyed_score(genome, m):
    """O4's candidate on build(genome, m): the value keyed per querying
    value (startkey_value mode 'mixed') against W^2 N, with the joint
    value against W^2 N, and N and W."""
    rels = build(genome, m)
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    mixed, _held = startkey_value(rels, mode='mixed')
    joint, _held = startkey_value(rels, mode='joint')
    ww = w * w * n
    return mixed / ww, joint / ww, n, w


SEARCHES = {'single': (single_score, 'single cuts', 'open', 'W^2N'),
            'third': (third_score, 'third steps', 'two-phase', 'W^2N'),
            'meeting': (meeting_score, 'meeting states', 'third steps', 'W N'),
            'keyed': (keyed_score, 'keyed per value', 'joint', 'W^2N'),
            'phase': (phase_score, 'fat-thin phase', 'two-phase', 'W^2N'),
            'rest': (rest_score, 'rest pairs past 2W holders', 'at most 2W', 'W^2N')}


def part_ssearch(m, rounds, widths, save=None, target='single'):
    """At each width, hill-climb over random staircase unions with hubs on
    a score from SEARCHES (O5's single-value cuts, the wedge phase's third
    steps or meeting states, the value keyed per querying value, or the
    two-phase value's fat-thin phase), then
    regrow the best at 2m and 4m. With save, writes
    each width's best genome to save + '_w<width>.json' in the form
    wedgegrow reads."""
    score, label, other, unit = SEARCHES[target]
    for w in widths:
        rng = random.Random(7193 + w)
        genome = {(i, c): random_gene(rng) for i in range(6) for c in range(w)}
        best, aux, n, wm = score(genome, m)
        print(f'{label} search at width {w}, m = {m}: start {best:.4f} {unit} ({other} {aux:.4f}, N {n}, W {wm})',
              flush=True)
        for step in range(1, rounds + 1):
            trial = dict(genome)
            for _ in range(rng.choice((1, 1, 2, 3))):
                trial[(rng.randrange(6), rng.randrange(w))] = random_gene(rng)
            s, aux, n, wm = score(trial, m)
            if s > best:
                best, genome = s, trial
            print(f'[{step}/{rounds} rounds] w {w} trial {s:.4f} best {label} {best:.4f} {unit} '
                  f'({other} {aux:.4f}, last N {n}, W {wm})', flush=True)
        if save:
            with open(f'{save}_w{w}.json', 'w', encoding='utf-8') as out:
                json.dump([[i, c, *gene] for (i, c), gene in genome.items()], out)
        for mm in (m, 2 * m, 4 * m):
            s, aux, n, wm = score(genome, mm)
            print(f'  best at w {w}, m {mm:>5} N {n:>7} W {wm} | {label} {s:7.4f} {unit}, {other} {aux:7.4f}',
                  flush=True)


def part_rows(widths=(3, 4, 5, 6), cluster=False):
    """O5's rows family (rows_instance), or with cluster its shared form
    (cluster_instance): the opposite-rest value's B entries against the
    count its values' joins make, groups w^2 (w 2^(w-1) - w) with w groups
    (w^2 with cluster), with the open class and its single cuts, the
    opposite-rest and start-keyed values, and the route's cheapest value,
    against W^2 N."""
    from multi_base_hexagon_startkey import cluster_instance, rows_instance
    label = 'cluster' if cluster else 'rows'
    print(f"O5's {label} family: B entries against the values' count", flush=True)
    for step, w in enumerate(widths, 1):
        rels = (cluster_instance if cluster else rows_instance)(w)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        parts = {}
        size, held = startkey_value(rels, parts, mode='opposite')
        cheapest, routed_held, name, sizes = routed_value(rels)
        if not held == routed_held == cycle_count(rels):
            raise AssertionError(f'{label} w={w}: wrong hexagon count')
        total = parts['b_proc'] + parts['b_single'] + parts['b_onechain'] + parts['b_open']
        count = (w * w if cluster else w) * w * w * (w * 2 ** (w - 1) - w)
        ww = wm * wm * n
        print(f'[{step}/{len(widths)} done] {label} w={w} W {wm} N {n:>7} | B entries {total} against {count} '
              f'({total / ww:6.3f} W^2N; open {parts["b_open"] / ww:6.3f}, single cuts '
              f'{parts["b_open_in_single"] / ww:6.3f}) | opposite-rest {size / ww:6.3f}, start-keyed '
              f'{sizes["start-keyed"] / ww:6.3f}, cheapest {name} {cheapest / ww:6.3f} W^2N', flush=True)
        print('  every value: ' + ' '.join(f'{k} {v / ww:6.3f}' for k, v in sorted(sizes.items())), flush=True)


def cluster_count(w):
    """cluster_instance(w)'s tuples and its values' B entries, from its
    construction without building it."""
    g, band = w * w, 2 * (w - 1)
    k = w * ((1 << w) - w - 1)
    starts = g * w
    part = -(-k // band)
    pad = max((1 << (w - 1)) - 1 + starts, band + part) + 1 - band - w
    r1 = sum(min((i % band + 1) * part, k) - min(i % band * part, k) for i in range(g + band - 1))
    sizes = (g * (band + pad), r1, w * (w * 2 ** (w - 1) - w), w * starts * w, w * starts, 2 * starts)
    return sum(sizes), g * w * w * (w * 2 ** (w - 1) - w)


def subset_trie_nodes(w, lo=0, hi=64):
    """The internal nodes of rest_tree over every set of two or more of the
    chains 0 .. w - 1, shared by content: one per range lo .. hi - 1 and
    pair of nonempty halves, summed over the ranges below."""
    if hi - lo < 2:
        return 0
    mid = (lo + hi) // 2
    a, b = max(0, min(mid, w) - lo), max(0, min(hi, w) - mid)
    return (2 ** a - 1) * (2 ** b - 1) + subset_trie_nodes(w, lo, mid) + subset_trie_nodes(w, mid, hi)


def part_clustercount(widths):
    """cluster_count at each width: N, the B entries, and their ratio to
    W^2 N and W^3 N with W = w; and, per (segment, rest start), the B
    nodes' cost (each set S of two or more chains a node of 1 + 2 |S|)
    against the split trie's ('opposite-rest split tree': one C node of
    cost 3 per chain and 5 per shared internal node), over all of them
    against W^2 N."""
    print('Cluster family from its construction: N, B entries, ratios; B nodes against the split trie', flush=True)
    for w in widths:
        n, e = cluster_count(w)
        pairs = w ** 4
        whole = sum(math.comb(w, k) * (1 + 2 * k) for k in range(2, w + 1))
        trie = 3 * w + 5 * subset_trie_nodes(w)
        print(f'w {w:>2} N {n:>13} B entries {e:>16} | {e / (w * w * n):7.3f} W^2N, {e / (w ** 3 * n):6.3f} W^3N | '
              f'B nodes {pairs * whole / (w * w * n):7.3f}, split trie {pairs * trie / (w * w * n):6.3f} W^2N',
              flush=True)


def part_groute(path, m, rows=3):
    """Every value of the route on a saved search genome, regrown at m and
    the next rows - 1 doublings, against W^2 N, with the cheapest and the
    hexagons checked against closed walks."""
    with open(path, encoding='utf-8') as src:
        genome = {(i, c): (seed, run, hub_p, hub_frac) for i, c, seed, run, hub_p, hub_frac in json.load(src)}
    print(f'Route on the genome in {os.path.basename(path)}, regrown', flush=True)
    for step, mm in enumerate((m << k for k in range(rows)), 1):
        rels = build(genome, mm)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        size, held, name, sizes = routed_value(rels)
        if held != cycle_count(rels):
            raise AssertionError(f'm={mm}: wrong hexagon count')
        ww = wm * wm * n
        cells = ' '.join(f'{k} {v / ww:6.3f}' for k, v in sorted(sizes.items()))
        print(f'[{step}/{rows} done] m {mm:>5} N {n:>7} W {wm} | {cells} | cheapest {name} {size / ww:6.3f} W^2N',
              flush=True)


def part_wedgegrow(path, m, rows=4):
    """O1's quantities on a saved search genome regrown at m and the next
    rows - 1 doublings: the two-phase value's wedge phase against W^2 N,
    and summed over the high wedges the useful two-step states, meeting
    values and products against W N and the third steps against W^2 N."""
    with open(path, encoding='utf-8') as src:
        genome = {(i, c): (seed, run, hub_p, hub_frac) for i, c, seed, run, hub_p, hub_frac in json.load(src)}
    print(f'Wedge phase on the genome in {os.path.basename(path)}, regrown', flush=True)
    for step, mm in enumerate((m << k for k in range(rows)), 1):
        rels = build(genome, mm)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        parts, detail = [], collections.Counter()
        two, held = hybrid_value(rels, 4 * wm, parts, detail=detail)
        if held != cycle_count(rels):
            raise AssertionError(f'm={mm}: wrong hexagon count')
        ww, wn = wm * wm * n, wm * n
        print(f'[{step}/{rows} done] m {mm:>5} N {n:>7} W {wm} | two-phase {two / ww:6.3f}, wedge phase '
              f'{parts[0][0] / ww:6.3f} W^2N | useful two-step {detail["useful"] / wn:7.3f}, meeting values '
              f'{detail["meeting"] / wn:7.3f}, products {detail["products"] / wn:7.3f}, all two-step '
              f'{detail["two-step"] / wn:7.3f} W N | third steps {detail["third"] / ww:7.3f} W^2N', flush=True)


def part_oscan(m, mean_run, hub_p, hub_frac, scaled=False, widths=(4, 6, 8, 10, 12), run_scaled=False):
    """O1's quantities on one recipe at growing width, with the sum of the
    local degrees of the high wedges that carry hexagons: every chain of
    every relation is a staircase with the same mean run, hub chance and
    hub fraction, so only w changes, at the given widths over m values. With
    scaled, the hub fraction grows as w / 4, so the hubs keep their ratio
    to the wedge threshold 4W; with run_scaled, the mean run does, so the
    runs keep theirs."""
    print(f'O1 on one recipe (run {mean_run}{" times w/4" if run_scaled else ""}, hub chance {hub_p}, hub '
          f'fraction {hub_frac}{" times w/4" if scaled else ""}) over {m} values', flush=True)
    for step, w in enumerate(widths, 1):
        rng = random.Random(31 * w + m)
        frac = hub_frac * w / 4 if scaled else hub_frac
        run = mean_run * w / 4 if run_scaled else mean_run
        genome = {(i, c): (rng.randrange(10 ** 9), run, hub_p, frac) for i in range(6) for c in range(w)}
        rels = build(genome, m)
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        parts, detail = [], collections.Counter()
        per_wedge = []
        two, held = hybrid_value(rels, 4 * wm, parts, detail=detail, per_wedge=per_wedge)
        fat, fat_held = fat_thin_value(rels)
        if not held == fat_held == cycle_count(rels):
            raise AssertionError(f'w={w}: wrong hexagon count')
        ww, wn = wm * wm * n, wm * n
        print(f'[{step}/{len(widths)} done] w {w} W {wm} N {n:>7} | fat-thin {fat / ww:6.3f}, two-phase {two / ww:6.3f}, '
              f'wedge phase {parts[0][0] / ww:6.3f} W^2N | useful two-step {detail["useful"] / wn:7.3f}, meeting values '
              f'{detail["meeting"] / wn:7.3f}, products {detail["products"] / wn:7.3f}, sum of L over productive '
              f'high wedges {sum(lo for lo, _u in per_wedge) / wn:7.3f} W N | third steps '
              f'{detail["third"] / ww:6.3f}, all two-step states {detail["two-step"] / ww:6.3f} W^2N', flush=True)


def chain_rels(rng, size, w):
    """Six random unions of w chains over size values, drawn from one
    generator in turn (bscan's instances)."""
    return [chain_union(rng, size, w) for _ in range(6)]


def part_bsplit(only_chains=False, sizes=False, recipe_m=400):
    """O5's B entries split by the bounded classes, against W^2 N: entries
    whose meeting value was processed before the querying value (at most w
    per pair (z, x5)), entries alone in their B, entries of a B reached
    through one R2 chain (at most 3 w^2 N), and the open rest, on the
    families (unless only_chains) and random chain unions over 512
    values; with sizes, only chain unions at w = 5 over 512 to 4096
    values; with 'grid', chain unions at w = 4, 6, 8 and 10, each over
    512 to 4096 values; with 'recipe', O1's scaled recipe over
    recipe_m values."""
    from multi_base_hexagon_startkey import closers_instance, cross_instance, stagger_instance, subsets_instance
    rows = []
    if sizes == 'grid':
        rows += [(f'chains{size} w={w}', lambda w=w, size=size: chain_rels(random.Random(7919 * w + size), size, w))
                 for w in (4, 6, 8, 10) for size in (512, 1024, 2048, 4096)]
        only_chains, sizes = True, True
    elif sizes == 'recipe':
        for w in (4, 8, 12, 16):
            rng = random.Random(31 * w + recipe_m)
            genome = {(i, c): (rng.randrange(10 ** 9), 1.0, 0.05, 0.1 * w / 4) for i in range(6) for c in range(w)}
            rows.append((f'recipe w={w}', lambda g=genome: build(g, recipe_m)))
        only_chains, sizes = True, True
    elif sizes:
        rows += [(f'chains{size} w=5', lambda size=size: chain_rels(random.Random(7919 * 5 + size), size, 5))
                 for size in (512, 1024, 2048, 4096)]
        only_chains = True
    elif not only_chains:
        rows += [(label, make) for label, make in cases((2, 3, 4, 5)) if not label.startswith('band')]
        rows += [(f'closers w={w}', lambda w=w: closers_instance(w)) for w in (3, 4)]
        rows += [(f'stagger w={w} K={k}', lambda w=w, k=k: stagger_instance(w, k)) for w in (3, 4)
                 for k in (w, w * w)]
        rows += [(f'subsets w={w}', lambda w=w: subsets_instance(w)) for w in (3, 4)]
        rows += [(f'cross w={w}', lambda w=w: cross_instance(w)) for w in (3, 4)]
    for w in () if sizes else range(4, 8):
        rows.append((f'chains512 w={w}', lambda w=w: chain_rels(random.Random(7919 * w + 512), 512, w)))
    print("O5's B entries by class: z processed, alone in B, open; against W^2 N", flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        _size, held = startkey_value(rels, parts, mode='opposite')
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        ww = w * w * n
        total = parts['b_proc'] + parts['b_single'] + parts['b_onechain'] + parts['b_open']
        print(f'[{step}/{len(rows)} done] {label:<18} W {w} N {n:>7} | B entries {total / ww:7.4f}: processed '
              f'{parts["b_proc"] / ww:7.4f}, alone {parts["b_single"] / ww:7.4f}, one chain '
              f'{parts["b_onechain"] / ww:7.4f}, open {parts["b_open"] / ww:7.4f} (big cut '
              f'{parts["b_open_cut"] / ww:7.4f}, transversal {parts["b_open_trans"] / ww:7.4f}; in big cuts '
              f'{parts["b_open_in_big"] / ww:7.4f}, single cuts {parts["b_open_in_single"] / ww:7.4f}) W^2N',
              flush=True)


def part_wide():
    """O4 at larger width on random chain unions over 1024 values: the
    fat-thin, two-phase and joint values against W^2 N for w = 4 to 12."""
    from multi_base_hexagon_joint import joint_value
    rows = (4, 6, 8, 10, 12)
    print('Random chain unions over 1024 values at larger width, size / (W^2 N)', flush=True)
    for step, w in enumerate(rows, 1):
        rng = random.Random(104729 + w)
        rels = [chain_union(rng, 1024, w) for _ in range(6)]
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        fat, fat_held = fat_thin_value(rels)
        two, two_held = hybrid_value(rels, 4 * wm)
        joint, joint_held = joint_value(rels)
        if not fat_held == two_held == joint_held == cycle_count(rels):
            raise AssertionError(f'w={w}: wrong hexagon count')
        ww = wm * wm * n
        print(f'[{step}/{len(rows)} done] w {w} W {wm} N {n:>7} | fat-thin {fat / ww:6.3f} two-phase {two / ww:6.3f} '
              f'joint {joint / ww:6.3f} | cheapest {min(fat, two, joint) / (wm * n):6.3f} W N', flush=True)


def part_bscan():
    """The opposite-rest value's B nodes on random chain unions: for w = 2
    to 7 over 512 values, and at w = 4 over 512 to 2048 values, the B
    entries in their largest content per (two-step value, rest start),
    over all versions, the keys, and the opposite-rest, start-keyed and
    fat-thin sizes, against W^2 N."""
    rows = [(w, 512) for w in range(2, 8)] + [(4, 1024), (4, 2048)]
    print("Opposite-rest B nodes on random chain unions, against W^2 N", flush=True)
    for step, (w, size) in enumerate(rows, 1):
        rng = random.Random(7919 * w + size)
        rels = [chain_union(rng, size, w) for _ in range(6)]
        n = sum(len(r) for r in rels)
        wm = max(dilworth_width(r) for r in rels)
        opp_parts, key_parts = {}, {}
        opp, opp_held = startkey_value(rels, opp_parts, mode='opposite')
        key, key_held = startkey_value(rels, key_parts)
        fat, fat_held = fat_thin_value(rels)
        if not opp_held == key_held == fat_held == cycle_count(rels):
            raise AssertionError(f'w={w} n={size}: wrong hexagon count')
        ww = wm * wm * n
        kinds = opp_parts['kinds']
        b_cost = kinds.get('bB', 0) + kinds.get('fB', 0)
        print(f'[{step}/{len(rows)} done] w {w} over {size:>5} W {wm} N {n:>7} | B cost {b_cost / ww:7.4f}, entries '
              f'{opp_parts["b_largest"] / ww:7.4f} largest, {opp_parts["b_all_versions"] / ww:7.4f} all versions, '
              f'{opp_parts["b_keys"] / ww:7.4f} keys | opposite-rest {opp / ww:6.3f} start-keyed {key / ww:6.3f} '
              f'fat-thin {fat / ww:6.3f}', flush=True)


def main():
    if sys.argv[1:2] == ['bscan']:
        part_bscan()
        return
    if sys.argv[1:2] == ['wide']:
        part_wide()
        return
    if sys.argv[1:2] == ['bsplit']:
        mode = sys.argv[2] if len(sys.argv) > 2 else ''
        part_bsplit(mode == 'chains', mode if mode in ('recipe', 'grid') else mode == 'sizes',
                    int(sys.argv[3]) if mode == 'recipe' and len(sys.argv) > 3 else 400)
        return
    if sys.argv[1:2] == ['bsearch']:
        part_bsearch(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[4:]))
        return
    if sys.argv[1:2] == ['wuseful']:
        part_wuseful(tuple(sys.argv[2:]))
        return
    if sys.argv[1:2] == ['clustercount']:
        part_clustercount(tuple(int(a) for a in sys.argv[2:]) or tuple(range(3, 21)))
        return
    if sys.argv[1:2] in (['rows'], ['cluster']):
        part_rows(tuple(int(a) for a in sys.argv[2:]) or (3, 4, 5, 6), sys.argv[1] == 'cluster')
        return
    if sys.argv[1:2] in (['ssearch'], ['tsearch'], ['msearch'], ['ksearch'], ['psearch'], ['rsearch']):
        part_ssearch(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[5:]),
                     None if sys.argv[4] == '-' else sys.argv[4],
                     {'ssearch': 'single', 'tsearch': 'third', 'msearch': 'meeting',
                      'ksearch': 'keyed', 'psearch': 'phase', 'rsearch': 'rest'}[sys.argv[1]])
        return
    if sys.argv[1:2] == ['orest']:
        part_orest()
        return
    if sys.argv[1:2] == ['qcheck']:
        part_qcheck()
        return
    if sys.argv[1:2] == ['classes']:
        part_classes()
        return
    if sys.argv[1:2] == ['ebound']:
        part_ebound()
        return
    if sys.argv[1:2] == ['esearch']:
        part_esearch(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[4:]))
        return
    if sys.argv[1:2] == ['wcost']:
        part_wcost()
        return
    if sys.argv[1:2] == ['thresholds']:
        part_thresholds()
        return
    if sys.argv[1:2] == ['wbands']:
        part_wbands()
        return
    if sys.argv[1:2] == ['tscan']:
        part_tscan()
        return
    if sys.argv[1:2] == ['csearch']:
        part_csearch(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[4:]))
        return
    if sys.argv[1:2] == ['wtrend']:
        part_wtrend(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[4:]))
        return
    if sys.argv[1:2] == ['casec']:
        part_casec(tuple(int(a) for a in sys.argv[2:]) or (2, 3, 4, 5, 6))
        return
    if sys.argv[1:2] == ['perpair']:
        part_perpair(sys.argv[2] if len(sys.argv) > 2 else 'fixed')
        return
    if sys.argv[1:2] == ['pairmin']:
        part_pairmin(sys.argv[2:3] != ['noroute'])
        return
    if sys.argv[1:2] == ['cmatch']:
        part_cmatch(sys.argv[2:] or ['pooled:4', 'band:8,4,4,8,8,480', 'clone:8,8,8,8,480'])
        return
    if sys.argv[1:2] == ['cband']:
        part_cband(tuple(tuple(int(v) for v in a.split(',')) for a in sys.argv[2:]) or
                   ((4, 4, 2, 4, 4, 960), (8, 4, 4, 8, 8, 960), (12, 6, 4, 12, 12, 960), (16, 8, 4, 16, 16, 960)))
        return
    if sys.argv[1:2] == ['qsearch']:
        part_qsearch(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[4:]))
        return
    if sys.argv[1:2] == ['usearch']:
        part_usearch(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[4:]))
        return
    if sys.argv[1:2] == ['rsearch']:
        part_rsearch(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[4:]))
        return
    if sys.argv[1:2] == ['wmeet']:
        part_wmeet()
        return
    if sys.argv[1:2] == ['wmerged']:
        args = [int(a) for a in sys.argv[2:]]
        part_wmerged(tuple(tuple(args[i:i + 3]) for i in range(0, len(args), 3)) or
                     ((2, 16, 16), (3, 27, 27), (4, 64, 64)))
        return
    if sys.argv[1:2] in (['wconveyor'], ['wconveyorp'], ['wconveyorj']):
        args = [int(a) for a in sys.argv[2:]]
        part_wconveyor(tuple(tuple(args[i:i + 3]) for i in range(0, len(args), 3)) or
                       ((2, 32, 32), (3, 64, 64), (4, 96, 96), (5, 128, 128)), sys.argv[1] != 'wconveyor',
                       sys.argv[1] == 'wconveyorj')
        return
    if sys.argv[1:2] == ['bmult']:
        part_bmult()
        return
    if sys.argv[1:2] == ['lemmat']:
        part_lemmat()
        return
    if sys.argv[1:2] == ['groute']:
        part_groute(sys.argv[2], int(sys.argv[3]))
        return
    if sys.argv[1:2] == ['cshare']:
        mode = sys.argv[2] if len(sys.argv) > 2 else ''
        if mode.endswith('.json'):
            part_cshare(mode, sys.argv[3:4] == ['fat'])
        else:
            part_cshare({'all': True, 'hub': 'hub', 'fat': True, 'fathub': 'hub', 'pairs': 'pairs'}.get(mode, False),
                        mode in ('fat', 'fathub'))
        return
    if sys.argv[1:2] == ['lemmag']:
        part_lemmag()
        return
    if sys.argv[1:2] == ['poolwidth']:
        part_poolwidth()
        return
    if sys.argv[1:2] == ['gsplit']:
        part_gsplit(set(sys.argv[2:]) or None)
        return
    if sys.argv[1:2] == ['tightlow']:
        part_tightlow()
        return
    if sys.argv[1:2] == ['staircase']:
        part_staircase()
        return
    if sys.argv[1:2] == ['rustshift']:
        args = sys.argv[2:]
        nums = [int(a) for a in args if a.isdigit()]
        part_rustshift(tuple(zip(nums[0::2], nums[1::2])), 'stagger' in args,
                       [a for a in args if not a.isdigit() and a not in ('stagger', 'fingerprint')],
                       'fingerprint' in args)
        return
    if sys.argv[1:2] == ['rustcluster']:
        args = sys.argv[2:]
        part_rustcluster([int(a) for a in args if a.isdigit()],
                         [a for a in args if not a.isdigit() and a != 'fingerprint'], 'fingerprint' in args)
        return
    if sys.argv[1:2] == ['rustcheck']:
        part_rustcheck(int(sys.argv[2]) if len(sys.argv) > 2 else 30000)
        return
    if sys.argv[1:2] == ['shiftlattice']:
        flags = {'route', 'pairs', 'runs', 'keyed', 'stagger'}
        nums = [int(a) for a in sys.argv[2:] if a not in flags]
        part_shiftlattice(tuple(zip(nums[0::2], nums[1::2])) or None, 'route' in sys.argv[2:],
                          'pairs' in sys.argv[2:], 'runs' if 'runs' in sys.argv[2:] else 'leaves',
                          'keyed' in sys.argv[2:], 'stagger' in sys.argv[2:])
        return
    if sys.argv[1:2] == ['gphase']:
        for path in sys.argv[2:]:
            part_gphase(path)
        return
    if sys.argv[1:2] == ['mpop']:
        part_mpop()
        return
    if sys.argv[1:2] == ['keyed']:
        part_keyed(set(sys.argv[2:]) or None)
        return
    if sys.argv[1:2] == ['bothkinds']:
        part_bothkinds(tuple(int(a) for a in sys.argv[2:]) or (2, 3))
        return
    if sys.argv[1:2] == ['lockin']:
        args = [int(a) for a in sys.argv[2:]]
        part_lockin(tuple(tuple(args[i:i + 2]) for i in range(0, len(args), 2)) or
                    ((4, 1), (4, 3), (5, 3)))
        return
    if sys.argv[1:2] == ['contentkey']:
        part_contentkey(tuple(int(a) for a in sys.argv[2:]) or (2, 3, 4, 5, 6))
        return
    if sys.argv[1:2] == ['idlelean']:
        part_idlelean(tuple(int(a) for a in sys.argv[2:]) or (2, 3))
        return
    if sys.argv[1:2] == ['mixedfamily']:
        args = [int(a) for a in sys.argv[2:]]
        part_mixedfamily(tuple(tuple(args[i:i + 4]) for i in range(0, len(args), 4)) or
                         ((2, 1, 1, 4), (3, 1, 2, 8), (4, 2, 1, 16)))
        return
    if sys.argv[1:2] == ['wentered']:
        args = [int(a) for a in sys.argv[2:]]
        part_wentered(tuple(tuple(args[i:i + 3]) for i in range(0, len(args), 3)) or
                      ((2, 16, 16), (3, 54, 81), (4, 128, 256)))
        return
    if sys.argv[1:2] == ['union']:
        part_union(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
        return
    if sys.argv[1:2] == ['wfan']:
        args = [int(a) for a in sys.argv[2:]]
        part_wfan(tuple(tuple(args[i:i + 4]) for i in range(0, len(args), 4)) or
                  ((2, 16, 16, 4), (2, 64, 64, 4), (3, 81, 81, 9), (4, 64, 64, 16), (5, 125, 125, 25)))
        return
    if sys.argv[1:2] == ['wclosed']:
        part_wclosed(tuple(int(a) for a in sys.argv[2:]) or (2, 3, 4, 5, 6))
        return
    if sys.argv[1:2] == ['heavy']:
        part_heavy()
        return
    if sys.argv[1:2] == ['wfamilies']:
        part_wfamilies()
        return
    if sys.argv[1:2] == ['wslope']:
        part_wslope(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
        return
    if sys.argv[1:2] == ['phases']:
        part_phases()
        return
    if sys.argv[1:2] == ['listings']:
        part_listings()
        return
    if sys.argv[1:2] == ['shunt']:
        part_shunt(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[4:]))
        return
    if sys.argv[1:2] == ['tsearch']:
        part_tsearch(int(sys.argv[2]), int(sys.argv[3]), tuple(int(a) for a in sys.argv[4:]))
        return
    if sys.argv[1:2] == ['slope']:
        part_slope(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif sys.argv[1:2] == ['search']:
        part_search(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5] if len(sys.argv) > 5 else None)
    elif sys.argv[1:2] == ['oscan']:
        part_oscan(int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]),
                   sys.argv[6:7] == ['scaled'], tuple(int(a) for a in sys.argv[7:]) or (4, 6, 8, 10, 12),
                   sys.argv[6:7] == ['runs'])
    elif sys.argv[1:2] == ['wedgegrow']:
        part_wedgegrow(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 4)
    else:
        part_pay()


if __name__ == '__main__':
    main()
