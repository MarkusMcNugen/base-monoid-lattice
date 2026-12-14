"""The hexagon's fat-thin value with both halves of each product hash-consed
by content. In degree order each value v takes the live hexagons through
one of its fat tuples as the fat-thin order's two products. Fat forward
with all of v's backward starts is joined at each forward two-step value
y2 through a node G(y2) of the z after y2, each z with a node U(z) of the
x4 after it in the backward starts' two-step frontier, each x4 with a node
P(x4) of the backward starts it reaches; v's thin forward starts with its
fat backward starts are joined the mirror way at each backward two-step
value. P, U and G are hash-consed by content, so an identical path set is
paid for once whichever value lists it, and each meeting edge appears in
one node per value. Then v's fat tuples die and the all-thin remainder
goes to the plain degree order. Cycles held are checked against closed
walks.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, degree_order, dilworth_width  # noqa: E402
from multi_base_hexagon_fan import fan_instance  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value  # noqa: E402
from multi_base_hexagon_grid import grid_instance  # noqa: E402
from multi_base_hexagon_hybrid import hybrid_value  # noqa: E402
from multi_base_hexagon_nested import combined_instance, hub_diagonal_instance  # noqa: E402
from multi_base_hexagon_opposite import Shared, opposite_value, walk2  # noqa: E402
from multi_base_hexagon_tight import short_instance, spike_instance, tight_instance  # noqa: E402
from multi_base_k_cycle import hexagon_hub_instance, k_cycle_value  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def frontier(shared, starts, adj, dom, tag):
    """The two-step values next to the given thin starts, each mapped to
    (the node of the thin starts it reaches, how many)."""
    reach = collections.defaultdict(set)
    for s in starts:
        for u in adj.get(s, ()):
            reach[u].add(s)
    return {u: (shared.node((tag + 'P', dom, u, frozenset(ss)), len(ss)), len(ss)) for u, ss in reach.items()}


def joined(shared, near, mid_adj, front, mid_dom, far_key, tag):
    """The node of the live paths from one two-step value to the thin starts
    through the given frontier, with its hexagon count: near lists the z
    next to the two-step value and mid_adj the neighbors of each z on the
    frontier's side."""
    entries, count = [], 0
    for z in near:
        hits = [(u, front[u]) for u in mid_adj.get(z, ()) if u in front]
        if hits:
            content = frozenset((u, pid) for u, (pid, _c) in hits)
            entries.append((z, shared.node((tag + 'U', mid_dom, z, content), len(hits))))
            count += sum(c for _u, (_pid, c) in hits)
    if entries:
        shared.node((tag + 'G', far_key, frozenset(entries)), len(entries))
    return bool(entries), count


def joint_value(rels, parts=None):
    """Returns the size of the value and the hexagons it holds. With parts,
    sets the sizes of the per-value joins, the shared nodes (also by kind)
    and the all-thin remainder."""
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
    local, held = 0, 0
    for v in degree_order(deg):
        i, x = v
        back = (i - 1) % 6
        fwd_all = set(nxt[i].get(x, ()))
        bwd_all = set(prv[i].get(x, ()))
        fwd_fat = {y for y in fwd_all if out_run[i][(x, chain_of[i][(x, y)])] >= 2}
        bwd_fat = {u for u in bwd_all if in_run[back][(x, chain_of[back][(u, x)])] >= 2}
        if fwd_fat and bwd_all:
            f1, f2 = walk2(nxt, i, fwd_fat, 1)
            front = frontier(shared, bwd_all, prv[(i + 5) % 6], (i + 4) % 6, 'b')
            products = 0
            for y2, (paths, _preds) in f2.items():
                found, count = joined(shared, nxt[(i + 2) % 6].get(y2, ()), nxt[(i + 3) % 6], front,
                                      (i + 3) % 6, (y2, (i + 2) % 6), 'b')
                if found:
                    products += 1
                    held += paths * count
            if products:
                local += 2 + 2 * products + sum(1 + preds for level in (f1, f2) for _paths, preds in level.values())
        if fwd_all - fwd_fat and bwd_fat:
            b1, b2 = walk2(prv, i, bwd_fat, -1)
            front = frontier(shared, fwd_all - fwd_fat, nxt[(i + 1) % 6], (i + 2) % 6, 'f')
            products = 0
            for x4, (paths, _preds) in b2.items():
                found, count = joined(shared, prv[(i + 4) % 6].get(x4, ()), prv[(i + 3) % 6], front,
                                      (i + 3) % 6, (x4, (i + 4) % 6), 'f')
                if found:
                    products += 1
                    held += paths * count
            if products:
                local += 2 + 2 * products + sum(1 + preds for level in (b1, b2) for _paths, preds in level.values())
        for y in fwd_fat:
            nxt[i][x].discard(y)
            prv[(i + 1) % 6][y].discard(x)
        for u in bwd_fat:
            prv[i][x].discard(u)
            nxt[back][u].discard(x)
    rest = [{(x, y) for x, ys in nxt[i].items() for y in ys} for i in range(6)]
    s, h, _min_sum = k_cycle_value(rest)
    if parts is not None:
        parts.update(local=local, shared=shared.size, rest=s, kinds=dict(shared.by_kind))
    return local + shared.size + s, held + h


def cases(ladder):
    rng = random.Random(107)
    out = [('tight w=2', lambda: tight_instance(2)), ('tight w=3', lambda: tight_instance(3)),
           ('tight w=4', lambda: tight_instance(4)), ('tight w=5', lambda: tight_instance(5)),
           ('short w=3', lambda: short_instance(3)), ('short w=5', lambda: short_instance(5)),
           ('grid w=2', lambda: grid_instance(2)), ('grid w=4', lambda: grid_instance(4)),
           ('grid w=6', lambda: grid_instance(6)), ('fan w=2', lambda: fan_instance(2)),
           ('fan w=4', lambda: fan_instance(4)), ('hub d=32', lambda: hexagon_hub_instance(32)),
           ('hub diag d=32', lambda: hub_diagonal_instance(32, 32)),
           ('combined d=32', lambda: combined_instance(32)), ('spike d=32', lambda: spike_instance(32, 1024))]
    for w in ladder:
        out.append((f'band w={w}', lambda w=w: [band(512, w) for _ in range(6)]))
        out.append((f'chains w={w}', lambda w=w: [chain_union(rng, 512, w) for _ in range(6)]))
    return out


def routed_value(rels):
    """The cheapest of the fat-thin, two-phase (wedge thresholds 4W and
    16W, and at 4W with each half stored once by content, whole or by
    its first two levels and each meeting state or each meeting value's
    states, or with a mixed value's chain pairs grouped), opposite-pair,
    joint, start-keyed (its rest entries flat or as a trie over chains)
    and opposite-rest values (its B nodes whole, or split by chain under a
    flat top or a trie over chains), the value keyed per querying value
    (the cheapest of start-keyed, opposite-rest and joint keying at each,
    also with the two tries among them, or with new nodes priced over
    their uniform-run references) and the value keyed per rest start, on
    this instance: its
    size, the hexagons it holds, its name and every value's size. All
    must hold the same hexagons."""
    from multi_base_hexagon_startkey import startkey_value
    w = max(dilworth_width(r) for r in rels)
    built = {'fat-thin': fat_thin_value(rels), 'two-phase': hybrid_value(rels, 4 * w),
             'two-phase 16W': hybrid_value(rels, 16 * w),
             'two-phase shared': hybrid_value(rels, 4 * w, share_halves=True),
             'two-phase shared states': hybrid_value(rels, 4 * w, share_halves='state'),
             'two-phase shared merged': hybrid_value(rels, 4 * w, share_halves='state', merge_products=True),
             'two-phase continuations': hybrid_value(rels, 4 * w, share_halves='cont', merge_products=True),
             'two-phase shared values': hybrid_value(rels, 4 * w, share_halves='state', merge_products=True,
                                                     group_values=True),
             'two-phase continuations values': hybrid_value(rels, 4 * w, share_halves='cont', merge_products=True,
                                                            group_values=True),
             'two-phase keyed backward': hybrid_value(rels, 4 * w, share_halves='g'),
             'two-phase grouped': hybrid_value(rels, 4 * w, group_pairs=True),
             'opposite': opposite_value(rels), 'joint': joint_value(rels),
             'start-keyed': startkey_value(rels), 'start-keyed tree': startkey_value(rels, mode='starttree'),
             'opposite-rest': startkey_value(rels, mode='opposite'),
             'opposite-rest split': startkey_value(rels, mode='opposite2'),
             'opposite-rest split tree': startkey_value(rels, mode='opposite2tree'),
             'keyed per value': startkey_value(rels, mode='mixed'),
             'keyed per value with tries': startkey_value(rels, mode='mixedtree'),
             'keyed per rest start': startkey_value(rels, mode='perstart'),
             'keyed per value amortized': startkey_value(rels, mode='amortized'),
             'keyed by multiplicity': startkey_value(rels, mode='mult')}
    if len({h for _s, h in built.values()}) != 1:
        raise AssertionError(f'values disagree on the hexagons held: {built}')
    name = min(built, key=lambda k: built[k][0])
    return built[name][0], built[name][1], name, {k: s for k, (s, _h) in built.items()}


def whole_or_components(rels):
    """The cheaper of routed_value on the whole instance and
    component_routed_value, which prices each component at its own
    width: its size, the hexagons held, and 'whole' or 'components'."""
    whole, held, _name, _sizes = routed_value(rels)
    split, split_held, _chosen = component_routed_value(rels)
    if held != split_held:
        raise AssertionError(f'whole and split hold different hexagons: {held} and {split_held}')
    return (whole, held, 'whole') if whole <= split else (split, split_held, 'components')


def component_routed_value(rels):
    """routed_value on each connected component of the six relations (a
    value (domain, x) joined to (domain + 1, y) by each tuple), summed:
    the size, the hexagons held, and each component's chosen value with
    its size, largest first. A disjoint union then pays each part's
    cheapest value rather than one value for all."""
    parent = {}

    def find(a):
        while parent.setdefault(a, a) != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for i, rel in enumerate(rels):
        for x, y in rel:
            parent[find((i, x))] = find(((i + 1) % 6, y))
    parts = collections.defaultdict(lambda: [set() for _ in range(6)])
    for i, rel in enumerate(rels):
        for x, y in rel:
            parts[find((i, x))][i].add((x, y))
    size, held, chosen = 0, 0, []
    for part in parts.values():
        if not all(part):
            continue
        s, h, name, _sizes = routed_value(part)
        size += s
        held += h
        chosen.append((s, name))
    return size, held, sorted(chosen, reverse=True)


def part_route():
    rows = cases((2, 3, 4, 5, 6))
    print('Routed value: the cheapest of fat-thin, two-phase, opposite-pair, joint, start-keyed and opposite-rest '
          'per instance', flush=True)
    worst, wins = 0.0, collections.Counter()
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        size, held, name, sizes = routed_value(rels)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        ww = w * w * n
        worst = max(worst, size / ww)
        wins[name] += 1
        print(f'[{step}/{len(rows)} done] {label:<13} W {w} N {n:>7} | routed {size / ww:6.3f} W^2N by {name:<9} | '
              + ' '.join(f'{k} {s / ww:6.3f}' for k, s in sizes.items()), flush=True)
    print(f'  largest routed value {worst:.3f} W^2 N; chosen ' + ', '.join(f'{k} {c}' for k, c in wins.most_common()),
          flush=True)


def part_kinds(ladder):
    """The joint value's parts against W^2 N on bands and random chains at
    growing width, its shared nodes split by kind (b: thin backward starts,
    f: thin forward starts; P, U, G as in the module text)."""
    rng = random.Random(127)
    rows = [(f'{name} w={w}', make, w) for w in ladder
            for name, make in (('band', lambda w: [band(512, w) for _ in range(6)]),
                               ('chains', lambda w: [chain_union(rng, 512, w) for _ in range(6)]))]
    print('Joint value by part against W^2 N', flush=True)
    for step, (label, make, w_arg) in enumerate(rows, 1):
        rels = make(w_arg)
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        size, held = joint_value(rels, parts)
        fat, _fat_held = fat_thin_value(rels)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        ww = w * w * n
        kinds = ' '.join(f'{k} {v / ww:5.3f}' for k, v in sorted(parts['kinds'].items()))
        print(f'[{step}/{len(rows)} done] {label:<10} W {w} N {n:>6} | joint {size / ww:6.3f} fat-thin {fat / ww:6.3f} | '
              f'joins {parts["local"] / ww:5.3f} rest {parts["rest"] / ww:5.3f} | '
              f'shared {kinds}', flush=True)


def main():
    if sys.argv[1:2] == ['kinds']:
        part_kinds(tuple(int(a) for a in sys.argv[2:]) or (2, 3, 4, 5, 6))
        return
    if sys.argv[1:2] == ['route']:
        part_route()
        return
    rows = cases((2, 3, 4, 5, 6))
    print('Joint value against the opposite-pair, fat-thin and two-phase values, size / (W^2 N)', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        size, held = joint_value(rels, parts)
        opp, opp_held = opposite_value(rels)
        fat, fat_held = fat_thin_value(rels)
        two, two_held = hybrid_value(rels, 4 * w)
        want = cycle_count(rels)
        if (held, opp_held, fat_held, two_held) != (want, want, want, want):
            raise AssertionError(f'{label}: held {held}, {opp_held}, {fat_held}, {two_held} of {want}')
        ww = w * w * n
        print(f'[{step}/{len(rows)} done] {label:<13} W {w} N {n:>7} hexagons {want:>10} | joint '
              f'{size / ww:6.3f} W^2N ({size / n:7.2f} N, shared {parts["shared"] / ww:6.3f} W^2N) | '
              f'opposite {opp / ww:6.3f} fat-thin {fat / ww:6.3f} two-phase {two / ww:6.3f}', flush=True)


if __name__ == '__main__':
    main()
