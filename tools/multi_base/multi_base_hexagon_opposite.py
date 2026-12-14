"""The hexagon's fat-thin value with its thin starts keyed by opposite pairs.
In degree order each value v takes the live hexagons through one of its fat
tuples as three products: fat forward with fat backward, walked as in the
fat-thin order; fat forward with each thin backward start x5, joined at v's
forward two-step values y2 through a shared node for the live paths from
y2 to x5; each thin forward start y1 with fat backward, joined at v's
backward two-step values x4 through a shared node for the live paths from
y1 to x4. Shared nodes are hash-consed by content, so an identical path set
is paid for once. Then v's fat tuples die, and the all-thin remainder goes
to the plain degree order. Cycles held are checked against closed walks.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width  # noqa: E402
from multi_base_hexagon_fan import fan_instance  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value, piece  # noqa: E402
from multi_base_hexagon_grid import grid_instance  # noqa: E402
from multi_base_hexagon_hybrid import hybrid_value  # noqa: E402
from multi_base_hexagon_nested import combined_instance, hub_diagonal_instance  # noqa: E402
from multi_base_hexagon_tight import short_instance, spike_instance, tight_instance  # noqa: E402
from multi_base_k_cycle import hexagon_hub_instance, k_cycle_value  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


class Shared:
    """Hash-consed path sets; a node costs one plus two per entry, paid the
    first time its content appears, and its cost is also tallied under the
    kind its content names first."""

    def __init__(self):
        self.ids = {}
        self.size = 0
        self.by_kind = collections.Counter()

    def node(self, content, entries):
        key = self.ids.get(content)
        if key is None:
            key = self.ids[content] = len(self.ids)
            self.size += 1 + 2 * entries
            self.by_kind[content[0]] += 1 + 2 * entries
        return key


def walk2(adj, i, start, sign):
    """Levels 1 and 2 of live paths from a given first level, each a map from
    a value to [paths reaching it, distinct predecessors]."""
    level = {y: [1, 1] for y in start}
    dom = (i + sign) % 6
    grown = {}
    for u, (paths, _preds) in level.items():
        for y in adj[dom].get(u, ()):
            slot = grown.setdefault(y, [0, 0])
            slot[0] += paths
            slot[1] += 1
    return level, grown


def opposite_value(rels, parts=None):
    """Returns the size of the value and the hexagons it holds. With parts,
    sets the sizes of the fat-fat products, the per-value joins, the shared
    nodes and the all-thin remainder."""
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
    shared = Shared()
    fat_fat, local, held = 0, 0, 0
    for v in sorted(deg, key=lambda key: -deg[key]):
        i, x = v
        back = (i - 1) % 6
        fwd_all = set(nxt[i].get(x, ()))
        bwd_all = set(prv[i].get(x, ()))
        fwd_fat = {y for y in fwd_all if out_run[i][(x, chain_of[i][(x, y)])] >= 2}
        bwd_fat = {u for u in bwd_all if in_run[back][(x, chain_of[back][(u, x)])] >= 2}
        if fwd_fat and bwd_fat:
            s, h, _e_f, _e_b, _hv = piece(nxt, prv, i, fwd_fat, bwd_fat)
            fat_fat += s
            held += h
        if fwd_fat and bwd_all - bwd_fat:
            f1, f2 = walk2(nxt, i, fwd_fat, 1)
            used = 0
            for x5 in bwd_all - bwd_fat:
                into = prv[(i + 5) % 6].get(x5, set())
                products = 0
                for y2, (paths, _preds) in f2.items():
                    entries, count = [], 0
                    for z in nxt[(i + 2) % 6].get(y2, ()):
                        x4s = nxt[(i + 3) % 6].get(z, set()) & into
                        if x4s:
                            entries.append((z, shared.node(('H', (i + 3) % 6, z, x5, frozenset(x4s)), len(x4s))))
                            count += len(x4s)
                    if entries:
                        shared.node(('G', (i + 2) % 6, y2, x5, frozenset(entries)), len(entries))
                        products += 1
                        held += paths * count
                if products:
                    used += 1
                    local += 2 + 2 * products
            if used:
                local += sum(1 + preds for level in (f1, f2) for _paths, preds in level.values())
        if fwd_all - fwd_fat and bwd_fat:
            b1, b2 = walk2(prv, i, bwd_fat, -1)
            used = 0
            for y1 in fwd_all - fwd_fat:
                outs = nxt[(i + 1) % 6].get(y1, set())
                products = 0
                for x4, (paths, _preds) in b2.items():
                    entries, count = [], 0
                    for z in prv[(i + 4) % 6].get(x4, ()):
                        y2s = prv[(i + 3) % 6].get(z, set()) & outs
                        if y2s:
                            entries.append((z, shared.node(('H2', (i + 3) % 6, z, y1, frozenset(y2s)), len(y2s))))
                            count += len(y2s)
                    if entries:
                        shared.node(('G2', (i + 4) % 6, x4, y1, frozenset(entries)), len(entries))
                        products += 1
                        held += paths * count
                if products:
                    used += 1
                    local += 2 + 2 * products
            if used:
                local += sum(1 + preds for level in (b1, b2) for _paths, preds in level.values())
        for y in fwd_fat:
            nxt[i][x].discard(y)
            prv[(i + 1) % 6][y].discard(x)
        for u in bwd_fat:
            prv[i][x].discard(u)
            nxt[back][u].discard(x)
    rest = [{(x, y) for x, ys in nxt[i].items() for y in ys} for i in range(6)]
    s, h, _min_sum = k_cycle_value(rest)
    if parts is not None:
        parts.update(fat_fat=fat_fat, local=local, shared=shared.size, rest=s)
    return fat_fat + local + shared.size + s, held + h


def part_widths(ladder):
    """Bands and random chains at growing width: the opposite-pair value and
    its shared nodes against W^2 N, beside the fat-thin and two-phase values."""
    rng = random.Random(101)
    cases = [(f'{name} w={w}', make, w) for w in ladder
             for name, make in (('band', lambda w: [band(512, w) for _ in range(6)]),
                                ('chains', lambda w: [chain_union(rng, 512, w) for _ in range(6)]))]
    print('Opposite-pair value at growing width: size and shared nodes against W^2 N', flush=True)
    for step, (label, make, w_arg) in enumerate(cases, 1):
        rels = make(w_arg)
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        size, held = opposite_value(rels, parts)
        fat, _fat_held = fat_thin_value(rels)
        two, _two_held = hybrid_value(rels, 4 * w)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        ww = w * w * n
        print(f'[{step}/{len(cases)} done] {label:<10} W {w} N {n:>7} | opposite {size / ww:6.3f} W^2N, '
              f'shared {parts["shared"] / ww:6.3f} W^2N | fat-thin {fat / ww:6.3f} two-phase {two / ww:6.3f}',
              flush=True)


def main():
    if sys.argv[1:2] == ['widths']:
        part_widths(tuple(int(a) for a in sys.argv[2:]) or (2, 3, 4, 5, 6))
        return
    rng = random.Random(89)
    cases = [('tight w=2', lambda: tight_instance(2)), ('tight w=3', lambda: tight_instance(3)),
             ('tight w=4', lambda: tight_instance(4)), ('tight w=5', lambda: tight_instance(5)),
             ('short w=3', lambda: short_instance(3)), ('short w=5', lambda: short_instance(5)),
             ('grid w=2', lambda: grid_instance(2)), ('grid w=4', lambda: grid_instance(4)),
             ('grid w=6', lambda: grid_instance(6)), ('fan w=2', lambda: fan_instance(2)),
             ('fan w=4', lambda: fan_instance(4)), ('hub d=32', lambda: hexagon_hub_instance(32)),
             ('hub diag d=32', lambda: hub_diagonal_instance(32, 32)),
             ('combined d=32', lambda: combined_instance(32)), ('spike d=32', lambda: spike_instance(32, 1024)),
             ('band w=2', lambda: [band(512, 2) for _ in range(6)]),
             ('band w=4', lambda: [band(512, 4) for _ in range(6)]),
             ('chains w=2', lambda: [chain_union(rng, 512, 2) for _ in range(6)]),
             ('chains w=4', lambda: [chain_union(rng, 512, 4) for _ in range(6)])]
    print('Opposite-pair value against the fat-thin and two-phase values: size / (W^2 N) and size / N',
          flush=True)
    for step, (label, make) in enumerate(cases, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        size, held = opposite_value(rels, parts)
        fat, fat_held = fat_thin_value(rels)
        two, two_held = hybrid_value(rels, 4 * w)
        want = cycle_count(rels)
        if (held, fat_held, two_held) != (want, want, want):
            raise AssertionError(f'{label}: held {held}, {fat_held}, {two_held} of {want}')
        ww = w * w * n
        print(f'[{step}/{len(cases)} done] {label:<13} W {w} N {n:>7} hexagons {want:>10} | opposite '
              f'{size / ww:6.3f} W^2N ({size / n:7.2f} N: fat-fat {parts["fat_fat"] / n:6.2f}, joins '
              f'{parts["local"] / n:6.2f}, shared {parts["shared"] / n:6.2f}, rest {parts["rest"] / n:6.2f}) | '
              f'fat-thin {fat / ww:6.3f} two-phase {two / ww:6.3f}', flush=True)


if __name__ == '__main__':
    main()
