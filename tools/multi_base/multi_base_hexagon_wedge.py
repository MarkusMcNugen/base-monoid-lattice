"""The hexagon's value in wedge order. A wedge is a value with one incoming
chain and one outgoing chain; its local degree is the value's run length in
each, so tuples in other chains do not count. A hexagon is taken at its
first wedge in non-increasing local degree and keyed at the value opposite
by the chain pair it uses there, which keeps every group a product. Half
paths are walked over (value, chain) states, each step through a wedge not
yet taken. Size and cycles held are checked against closed walks, beside
the fat-thin value.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value  # noqa: E402
from multi_base_hexagon_grid import grid_instance  # noqa: E402
from multi_base_hexagon_nested import (  # noqa: E402
    combined_instance, hub_diagonal_instance, pair_explosion_instance)
from multi_base_k_cycle import hexagon_hub_instance  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def half(adj, j, x, first_chain, sign, done):
    """Levels 1 to 3 of half paths from x whose first tuple is in
    first_chain, as maps from (value, chain at the value toward x's side of
    the walk) to [paths, distinct predecessors]."""
    level = {}
    for y, c in adj[j].get(x, ()):
        if c == first_chain:
            slot = level.setdefault((y, c), [0, 0])
            slot[0] += 1
            slot[1] += 1
    levels = [level]
    dom = (j + sign) % 6
    for _ in range(2):
        grown = {}
        for (u, c_near), (paths, _preds) in level.items():
            for y, c_far in adj[dom].get(u, ()):
                key = (dom, u, c_near, c_far) if sign > 0 else (dom, u, c_far, c_near)
                if key in done:
                    continue
                slot = grown.setdefault((y, c_far), [0, 0])
                slot[0] += paths
                slot[1] += 1
        levels.append(grown)
        level = grown
        dom = (dom + sign) % 6
    return levels


def half_edges(adj, j, x, first_chain, sign, done):
    """The tuples the half walk of half() pays for, as (relation, start,
    end): those of steps 1 and 2 in a list, once per walk state, and those
    of step 3 grouped by the value they reach."""
    level = set()
    paid = []
    for y, c in adj[j].get(x, ()):
        if c == first_chain:
            level.add((y, c))
            paid.append((j, x, y) if sign > 0 else ((j - 1) % 6, y, x))
    dom = (j + sign) % 6
    third = collections.defaultdict(list)
    for step in (2, 3):
        grown = set()
        for u, c_near in level:
            for y, c_far in adj[dom].get(u, ()):
                key = (dom, u, c_near, c_far) if sign > 0 else (dom, u, c_far, c_near)
                if key in done:
                    continue
                grown.add((y, c_far))
                t = (dom, u, y) if sign > 0 else ((dom - 1) % 6, y, u)
                if step == 2:
                    paid.append(t)
                else:
                    third[y].append(t)
        level = grown
        dom = (dom + sign) % 6
    return paid, third


def wedge_value(rels):
    """Returns the size of the value and the hexagons it holds."""
    chain_of = [{} for _ in range(6)]
    for i, rel in enumerate(rels):
        for c, chain in enumerate(chain_partition(rel)):
            for t in chain:
                chain_of[i][t] = c
    out_len, in_len = collections.Counter(), collections.Counter()
    nxt = [collections.defaultdict(list) for _ in range(6)]
    prv = [collections.defaultdict(list) for _ in range(6)]
    for i, rel in enumerate(rels):
        j = (i + 1) % 6
        for x, y in rel:
            c = chain_of[i][(x, y)]
            out_len[(i, x, c)] += 1
            in_len[(j, y, c)] += 1
            nxt[i][x].append((y, c))
            prv[j][y].append((x, c))
    local = {}
    for j in range(6):
        for x in set(nxt[j]) & set(prv[j]):
            ins = {c for _u, c in prv[j][x]}
            outs = {c for _y, c in nxt[j][x]}
            for a in ins:
                for b in outs:
                    local[(j, x, a, b)] = in_len[(j, x, a)] + out_len[(j, x, b)]
    done = set()
    size, held = 0, 0
    for wedge in sorted(local, key=lambda key: (-local[key], key)):
        j, x, a, b = wedge
        fwd = half(nxt, j, x, b, 1, done)
        bwd = half(prv, j, x, a, -1, done)
        zdom = (j + 3) % 6
        ends = collections.defaultdict(list)
        for (z, c_in), (paths, _preds) in fwd[-1].items():
            ends[z].append((c_in, paths))
        products = 0
        need_f, need_b = set(), set()
        for (z, c_out), (bpaths, _bpreds) in bwd[-1].items():
            for c_in, fpaths in ends.get(z, ()):
                if (zdom, z, c_in, c_out) in done:
                    continue
                products += 1
                held += fpaths * bpaths
                need_f.add((z, c_in))
                need_b.add((z, c_out))
        if products:
            size += sum(1 + preds for level in fwd[:-1] + bwd[:-1] for _paths, preds in level.values())
            size += sum(1 + fwd[-1][k][1] for k in need_f) + sum(1 + bwd[-1][k][1] for k in need_b)
            size += 4 * products + 1
        done.add(wedge)
    return size, held


def main():
    rng = random.Random(59)
    cases = [('hub d=32', hexagon_hub_instance(32)),
             ('pair explosion d=32', pair_explosion_instance(32, 32)),
             ('hub with diagonal d=32', hub_diagonal_instance(32, 32)),
             ('combined d=32', combined_instance(32)),
             ('grid w=2', grid_instance(2)),
             ('grid w=4', grid_instance(4)),
             ('grid w=6', grid_instance(6)),
             ('grid w=8', grid_instance(8)),
             ('band w=1', [band(256, 1) for _ in range(6)]),
             ('band w=2', [band(256, 2) for _ in range(6)]),
             ('band w=4', [band(256, 4) for _ in range(6)]),
             ('chains w=2', [chain_union(rng, 512, 2) for _ in range(6)]),
             ('chains w=4', [chain_union(rng, 512, 4) for _ in range(6)])]
    print('Wedge order against the fat-thin order: hexagon value size / N', flush=True)
    for step, (label, rels) in enumerate(cases, 1):
        n = sum(len(rel) for rel in rels)
        w = max(dilworth_width(rel) for rel in rels)
        size, held = wedge_value(rels)
        fat, fat_held = fat_thin_value(rels)
        want = cycle_count(rels)
        if held != want or fat_held != want:
            raise AssertionError(f'{label}: held {held} and {fat_held} of {want} hexagons')
        print(f'[{step}/{len(cases)} done] {label:<22} w {w} N {n:>7} hexagons {want:>11} '
              f'| wedge size/N {size / n:7.2f} size/(w^2 N) {size / (w * w * n):6.3f} '
              f'| fat-thin size/N {fat / n:7.2f}', flush=True)


if __name__ == '__main__':
    main()
