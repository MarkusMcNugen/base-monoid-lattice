"""The hexagon's value with fat and thin tuples, one degree order, no
coloring. A tuple is fat at an endpoint when that endpoint's run in the
tuple's chain has two or more values, and thin otherwise. In degree order
each value v takes the live hexagons through it that use one of its fat
tuples, as two products (a fat forward tuple with any backward one, a thin
forward tuple with a fat backward one), and then deletes its fat tuples;
its thin tuples stay. A hexagon is taken at its first vertex with a fat
incident tuple. What is left uses only tuples thin at both ends, a graph of
degree at most 2w per value, and is kept by the plain degree order. The
size is checked against w^4 N and the chain colorings.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, degree_order, dilworth_width  # noqa: E402
from multi_base_hexagon_colored import colored_value  # noqa: E402
from multi_base_hexagon_nested import (  # noqa: E402
    combined_instance, hub_diagonal_instance, pair_explosion_instance)
from multi_base_k_cycle import hexagon_hub_instance, k_cycle_value  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def walk_from(adj, i, start, sign):
    """Levels 1 to 3 of live paths from a given first level, each a map from
    a value to [paths reaching it, distinct predecessors]."""
    level = {y: [1, 1] for y in start}
    levels = [level]
    dom = (i + sign) % 6
    for _ in range(2):
        nxt_dom = (dom + sign) % 6
        grown = {}
        for u, (paths, _preds) in level.items():
            for y in adj[dom].get(u, ()):
                slot = grown.setdefault(y, [0, 0])
                slot[0] += paths
                slot[1] += 1
        levels.append(grown)
        level = grown
        dom = nxt_dom
    return levels


def piece(nxt, prv, i, fwd_start, bwd_start, heavy_w=None, bwd_fat=None, sharing=None):
    """Size, hexagons, meeting edges (forward, backward), and a tuple for
    the product of v's given first levels: with heavy_w, the backward
    two-step values receiving more than heavy_w meeting values, the meeting
    values they receive in all, the meeting values, the backward meeting
    edges reached from the starts in bwd_fat and from the others, and the
    meeting values the others reach; zeros without. With sharing, counts
    each backward meeting edge reached from the others once per value."""
    fwd = walk_from(nxt, i, fwd_start, 1)
    bwd = walk_from(prv, i, bwd_start, -1)
    meet = [z for z in fwd[-1] if z in bwd[-1]]
    if not meet:
        return 0, 0, 0, 0, (0, 0, 0, 0, 0, 0)
    heavy = (0, 0, 0, 0, 0, 0)
    if heavy_w is not None:
        received = collections.Counter(x4 for z in meet for x4 in nxt[(i + 3) % 6].get(z, ())
                                       if x4 in bwd[1])
        split, thin_meet, walk = [], 0, [{}, {}, {}]
        for part in (bwd_start & bwd_fat, bwd_start - bwd_fat):
            walk = walk_from(prv, i, part, -1) if part else [{}, {}, {}]
            split.append(sum(walk[-1][z][1] for z in meet if z in walk[-1]))
            thin_meet = sum(1 for z in meet if z in walk[-1])
        if sharing is not None:
            for z in meet:
                if z in walk[-1]:
                    for x4 in nxt[(i + 3) % 6].get(z, ()):
                        if x4 in walk[1]:
                            sharing[((i + 3) % 6, z, x4)] += 1
        heavy = (sum(1 for c in received.values() if c > heavy_w),
                 sum(c for c in received.values() if c > heavy_w), len(meet), split[0], split[1], thin_meet)
    size = sum(1 + preds for level in fwd[:-1] + bwd[:-1] for _paths, preds in level.values())
    size += sum(2 + fwd[-1][z][1] + bwd[-1][z][1] for z in meet) + 4 * len(meet) + 1
    return (size, sum(fwd[-1][z][0] * bwd[-1][z][0] for z in meet),
            sum(fwd[-1][z][1] for z in meet), sum(bwd[-1][z][1] for z in meet), heavy)


def fat_thin_value(rels, stats=None, sharing=None):
    """Returns the size of the value and the hexagons it holds. With stats,
    appends (degree, meeting edges on the side not bounded by the lemma,
    heavy backward predecessors, meeting values they receive, meeting values
    of the fat forward piece, its backward meeting edges from fat backward
    starts and from thin ones, and the meeting values thin ones reach) for
    each processed value. With stats and a Counter as sharing, counts for
    each R3 tuple the values listing it as a thin-start meeting edge."""
    heavy_w = max(dilworth_width(r) for r in rels) if stats is not None else None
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
    size, held = 0, 0
    for v in degree_order(deg):
        i, x = v
        back = (i - 1) % 6
        fwd_all = set(nxt[i].get(x, ()))
        bwd_all = set(prv[i].get(x, ()))
        fwd_fat = {y for y in fwd_all if out_run[i][(x, chain_of[i][(x, y)])] >= 2}
        bwd_fat = {u for u in bwd_all if in_run[back][(x, chain_of[back][(u, x)])] >= 2}
        edges, heavy = 0, (0, 0, 0, 0, 0, 0)
        for k, (fwd_start, bwd_start) in enumerate(((fwd_fat, bwd_all), (fwd_all - fwd_fat, bwd_fat))):
            if fwd_start and bwd_start:
                s, h, e_f, e_b, hv = piece(nxt, prv, i, fwd_start, bwd_start,
                                           heavy_w if k == 0 else None, bwd_fat,
                                           sharing if k == 0 else None)
                size += s
                held += h
                edges += e_b if k == 0 else e_f
                if k == 0:
                    heavy = hv
        if stats is not None and edges:
            stats.append((deg[v], edges) + heavy)
        for y in fwd_fat:
            nxt[i][x].discard(y)
            prv[(i + 1) % 6][y].discard(x)
        for u in bwd_fat:
            prv[i][x].discard(u)
            nxt[back][u].discard(x)
    rest = [{(x, y) for x, ys in nxt[i].items() for y in ys} for i in range(6)]
    s, h, _min_sum = k_cycle_value(rest)
    return size + s, held + h


def main():
    rng = random.Random(43)
    cases = [('hub d=32', hexagon_hub_instance(32)),
             ('pair explosion d=32', pair_explosion_instance(32, 32)),
             ('hub with diagonal d=32', hub_diagonal_instance(32, 32)),
             ('combined d=32', combined_instance(32)),
             ('band w=1', [band(256, 1) for _ in range(6)]),
             ('band w=2', [band(256, 2) for _ in range(6)]),
             ('band w=3', [band(256, 3) for _ in range(6)]),
             ('band w=4', [band(256, 4) for _ in range(6)]),
             ('chains w=2', [chain_union(rng, 512, 2) for _ in range(6)]),
             ('chains w=3', [chain_union(rng, 512, 3) for _ in range(6)]),
             ('chains w=4', [chain_union(rng, 512, 4) for _ in range(6)])]
    print('Fat and thin tuples: hexagon value against w^4 N and the colorings', flush=True)
    for step, (label, rels) in enumerate(cases, 1):
        n = sum(len(rel) for rel in rels)
        w = max(dilworth_width(rel) for rel in rels)
        size, held = fat_thin_value(rels)
        want = cycle_count(rels)
        if held != want:
            raise AssertionError(f'{label}: held {held} of {want} hexagons')
        colored, colored_held, _families, _worst = colored_value(rels) if w <= 3 else (0, want, 0, 0)
        if colored_held != want:
            raise AssertionError(f'{label}: colorings held {colored_held} of {want}')
        col = f'colorings size/N {colored / n:7.2f}' if colored else 'colorings skipped at w 4'
        print(f'[{step}/{len(cases)} done] {label:<22} w {w} N {n:>6} hexagons {want:>10} '
              f'| fat-thin size/N {size / n:7.2f} size/(w^4 N) {size / (n * w ** 4):6.3f} | {col}',
              flush=True)


if __name__ == '__main__':
    main()
