"""Nested values for the hexagon against the degree-ordered one. Values are
taken in non-increasing degree and each value v takes its live hexagons.
The degree-ordered value keys them by the value opposite v. The nested
value groups v's outer pairs (x1, x5) by the content of their middle
4-paths, keeps each distinct middle once for all v, and stores each group's
pairs as rectangles of rows with equal partner sets. The cheaper of the two
is also taken at each v. Every value's cycles are checked against
closed-walk counts.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width, slope  # noqa: E402
from multi_base_k_cycle import hexagon_hub_instance, walk  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def pair_explosion_instance(p, d):
    """Width 1. Each of p alphas has d forward and d backward neighbours,
    every pair of them joined through one shared path of three values."""
    rels = [set() for _ in range(6)]
    for s in range(p):
        for a in range(d):
            rels[0].add((s, s * d + a))
            rels[1].add((s * d + a, s))
            rels[4].add((s, s * d + a))
            rels[5].add((s * d + a, s))
        rels[2].add((s, s))
        rels[3].add((s, s))
    return rels


def add_hub_diagonal(rels, s, d):
    """Alpha s with d forward values x1_a and d backward values x5_b, all
    joined through one middle x2* -> d values z -> x4*, and each diagonal
    pair (x1_a, x5_a) also joined by a private path."""
    hub2, hub4 = s * (d + 1), s * (d + 1)
    for a in range(d):
        x1, x5 = s * d + a, s * d + a
        rels[0].add((s, x1))
        rels[5].add((x5, s))
        rels[1].add((x1, hub2))
        rels[4].add((hub4, x5))
        rels[2].add((hub2, s * 2 * d + a))
        rels[3].add((s * 2 * d + a, hub4))
        p2, p3, p4 = hub2 + 1 + a, s * 2 * d + d + a, hub4 + 1 + a
        rels[1].add((x1, p2))
        rels[2].add((p2, p3))
        rels[3].add((p3, p4))
        rels[4].add((p4, x5))


def hub_diagonal_instance(p, d):
    rels = [set() for _ in range(6)]
    for s in range(p):
        add_hub_diagonal(rels, s, d)
    return rels


def combined_instance(d):
    """d alphas, each with its own hub-and-diagonal structure and all
    sharing one middle as in the hexagon hub instance."""
    rels = [set() for _ in range(6)]
    big = 10 * d * d + 10
    for j in range(d):
        rels[1].add((big, big + j))
        rels[4].add((big + j, big))
        for t in range(d):
            rels[2].add((big + j, big + j * d + t))
            rels[3].add((big + j * d + t, big + j))
    for s in range(d):
        rels[0].add((s, big))
        rels[5].add((big, s))
        add_hub_diagonal(rels, s, d)
    return rels


def nested_groups(nxt, prv, i, x, dead):
    """v's outer pairs grouped by middle content: content -> {x1: {x5}},
    with the cycles they hold."""
    d1, d2, d3, d4, d5 = [(i + s) % 6 for s in range(1, 6)]
    outer = {x5 for x5 in prv[i].get(x, ()) if (d5, x5) not in dead}
    groups = collections.defaultdict(lambda: collections.defaultdict(set))
    held = 0
    for x1 in nxt[i].get(x, ()):
        if (d1, x1) in dead:
            continue
        left = collections.defaultdict(set)
        for x2 in nxt[d1].get(x1, ()):
            if (d2, x2) in dead:
                continue
            for x3 in nxt[d2].get(x2, ()):
                if (d3, x3) not in dead:
                    left[x3].add(x2)
        right = collections.defaultdict(lambda: collections.defaultdict(set))
        for x3 in left:
            for x4 in nxt[d3].get(x3, ()):
                if (d4, x4) in dead:
                    continue
                for x5 in nxt[d4].get(x4, ()):
                    if x5 in outer:
                        right[x5][x3].add(x4)
        for x5, by3 in right.items():
            content = frozenset((x3, frozenset(left[x3]), frozenset(x4s)) for x3, x4s in by3.items())
            groups[content][x1].add(x5)
            held += sum(len(left[x3]) * len(x4s) for x3, x4s in by3.items())
    return groups, held


def middle_size(content):
    return 1 + sum(1 + len(l2) + len(r4) for _x3, l2, r4 in content)


def rectangles(rows):
    """Rows with equal partner sets form one rectangle."""
    by_set = collections.defaultdict(int)
    for partners in rows.values():
        by_set[frozenset(partners)] += 1
    return sum(2 + count + len(partners) for partners, count in by_set.items())


def hexagon_values(rels):
    """Sizes of the degree-ordered, nested and per-v cheaper values, and the
    cycles the first two hold."""
    k = 6
    nxt = [collections.defaultdict(set) for _ in range(k)]
    prv = [collections.defaultdict(set) for _ in range(k)]
    for i, rel in enumerate(rels):
        for x, y in rel:
            nxt[i][x].add(y)
            prv[(i + 1) % k][y].add(x)
    deg = {}
    for i in range(k):
        for x in set(nxt[i]) | set(prv[i]):
            deg[(i, x)] = len(nxt[i][x]) + len(prv[i][x])
    dead = set()
    seen, used = set(), set()
    size_a = size_b = size_min = held_a = held_b = 0
    for v in sorted(deg, key=lambda key: -deg[key]):
        i, x = v
        fwd = walk(nxt, i, x, 3, 1, k, dead)
        bwd = walk(prv, i, x, 3, -1, k, dead)
        meet = [z for z in fwd[-1] if z in bwd[-1]]
        if not meet:
            dead.add(v)
            continue
        cost_a = sum(1 + preds for level in fwd[:-1] + bwd[:-1] for _paths, preds in level.values())
        cost_a += sum(2 + fwd[-1][z][1] + bwd[-1][z][1] for z in meet) + 4 * len(meet) + 1
        held_a += sum(fwd[-1][z][0] * bwd[-1][z][0] for z in meet)
        groups, held = nested_groups(nxt, prv, i, x, dead)
        held_b += held
        pairs = 1 + sum(1 + rectangles(rows) for rows in groups.values())
        new_b = sum(middle_size(c) for c in groups if c not in seen)
        new_min = sum(middle_size(c) for c in groups if c not in used)
        size_a += cost_a
        size_b += pairs + new_b
        seen.update(groups)
        if pairs + new_min < cost_a:
            size_min += pairs + new_min
            used.update(groups)
        else:
            size_min += cost_a
        dead.add(v)
    return size_a, size_b, size_min, held_a, held_b


def measure(step, total, label, rels):
    n = sum(len(rel) for rel in rels)
    w = max(dilworth_width(rel) for rel in rels)
    size_a, size_b, size_min, held_a, held_b = hexagon_values(rels)
    want = cycle_count(rels)
    if held_a != want or held_b != want:
        raise AssertionError(f'{label}: held {held_a} and {held_b} of {want} cycles')
    print(f'[{step}/{total} done] {label:<22} w {w} N {n:>7} cycles {want:>10} | size/N: '
          f'degree order {size_a / n:7.2f} nested {size_b / n:7.2f} cheaper {size_min / n:7.2f}',
          flush=True)
    return n, size_a, size_b, size_min


def main():
    rng = random.Random(29)
    ladder = (8, 16, 32)
    sweeps = [('hub', lambda d: hexagon_hub_instance(d)),
              ('pair explosion', lambda d: pair_explosion_instance(d, d)),
              ('hub with diagonal', lambda d: hub_diagonal_instance(d, d)),
              ('combined', combined_instance)]
    singles = [('band w=1', [band(256, 1) for _ in range(6)]),
               ('band w=2', [band(256, 2) for _ in range(6)]),
               ('band w=4', [band(256, 4) for _ in range(6)]),
               ('chains w=2', [chain_union(rng, 512, 2) for _ in range(6)]),
               ('chains w=4', [chain_union(rng, 512, 4) for _ in range(6)])]
    total = len(sweeps) * len(ladder) + len(singles)
    step = 0
    print('Hexagon values: degree order, nested, and the cheaper of the two at each v', flush=True)
    for name, build in sweeps:
        rows = collections.defaultdict(list)
        for d in ladder:
            step += 1
            n, a, b, m = measure(step, total, f'{name} d={d}', build(d))
            for key, val in (('N', n), ('a', a), ('b', b), ('m', m)):
                rows[key].append(val)
        print(f'  {name}: slope against N, degree order {slope(rows["N"], rows["a"]):.2f}, '
              f'nested {slope(rows["N"], rows["b"]):.2f}, cheaper {slope(rows["N"], rows["m"]):.2f}',
              flush=True)
    for label, rels in singles:
        step += 1
        measure(step, total, label, rels)


if __name__ == '__main__':
    main()
