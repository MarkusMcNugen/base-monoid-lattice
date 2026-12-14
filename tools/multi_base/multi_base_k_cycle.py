"""Degree-ordered shared values for k-cycles, measured against N w^e with
e = ceil((k - 2) / 2). Relation i joins domain i to domain i + 1 (mod k).
Values are taken in non-increasing degree, and a value v takes every live
k-cycle through it: the forward and backward path sets of r = floor(k / 2)
steps from v are shared nodes built level by level, an odd cycle closes by
an edge of the opposite relation between the two frontiers, and an even one
at a value both frontiers reach. The size counts every node and edge of
that DAG; the cycles it holds are checked against closed-walk counts.
"""
import collections
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, degree_order, dilworth_width, slope, uniform_random  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def walk(adj, i, x, steps, sign, k, dead):
    """Levels 1 .. steps of live paths from value x of domain i, each level a
    map from a value to [paths reaching it, distinct predecessors]."""
    levels = []
    frontier = {x: [1, 0]}
    dom = i
    for _ in range(steps):
        nxt_dom = (dom + sign) % k
        level = {}
        for y, (paths, _preds) in frontier.items():
            for z in adj[dom].get(y, ()):
                if (nxt_dom, z) in dead:
                    continue
                slot = level.setdefault(z, [0, 0])
                slot[0] += paths
                slot[1] += 1
        levels.append(level)
        frontier = level
        dom = nxt_dom
    return levels


def k_cycle_value(rels):
    """Returns the size of the shared value, the cycles it holds, and the
    sum over edges of the smaller endpoint degree."""
    k = len(rels)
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
    min_sum = sum(min(deg[(i, x)], deg[((i + 1) % k, y)])
                  for i, rel in enumerate(rels) for x, y in rel)
    r = k // 2
    dead = set()
    size, held = 0, 0
    for v in degree_order(deg):
        i, x = v
        fwd = walk(nxt, i, x, r, 1, k, dead)
        bwd = walk(prv, i, x, r, -1, k, dead)
        products = 0
        need_f, need_b = set(), set()
        if k % 2:
            mid = nxt[(i + r) % k]
            for b, (pb, _p) in fwd[-1].items():
                for c in mid.get(b, ()):
                    if c in bwd[-1]:
                        products += 1
                        held += pb * bwd[-1][c][0]
                        need_f.add(b)
                        need_b.add(c)
        else:
            for z, (pf, _p) in fwd[-1].items():
                if z in bwd[-1]:
                    products += 1
                    held += pf * bwd[-1][z][0]
                    need_f.add(z)
                    need_b.add(z)
        if not products:
            dead.add(v)
            continue
        for levels in (fwd, bwd):
            for level in levels[:-1]:
                size += sum(1 + preds for _paths, preds in level.values())
        size += sum(1 + fwd[-1][z][1] for z in need_f)
        size += sum(1 + bwd[-1][z][1] for z in need_b)
        size += 4 * products + 1
        dead.add(v)
    return size, held, min_sum


def run_chains(rng, m, w, mean_run):
    """A union of w monotone chains over m x m, each made of runs that
    alternate vertical and horizontal, of lengths 1 + a geometric number
    with mean mean_run - 1: the vertex at a run's fixed end is a hub."""
    rel = set()
    for _ in range(w):
        a, b = rng.randrange(mean_run), rng.randrange(mean_run)
        vertical = rng.random() < 0.5
        while a < m and b < m:
            length = 1
            while rng.random() > 1 / mean_run:
                length += 1
            for _step in range(length):
                rel.add((a, b))
                if vertical:
                    b += 1
                else:
                    a += 1
                if a >= m or b >= m:
                    break
            vertical = not vertical
    return rel


def fit(ws, ns, sizes):
    """Least-squares exponent of size / N against w."""
    lx = [math.log(w) for w in ws]
    ly = [math.log(s / n) for s, n in zip(sizes, ns)]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)


def hexagon_hub_instance(d):
    """Width 2. Alphas v_0 .. v_(d-1) share one middle: x1 = 0, then d
    values x2_j, each with a run of d values z, each run closing at x4_j,
    then x5 = 0 back to every v. Each v also has d private hexagons, which
    raise its degree to 2d + 2, above every middle value's."""
    rels = [set() for _ in range(6)]
    for j in range(d):
        rels[1].add((0, j))
        rels[4].add((j, 0))
        for t in range(d):
            rels[2].add((j, j * d + t))
            rels[3].add((j * d + t, j))
    for s in range(d):
        rels[0].add((s, 0))
        rels[5].add((0, s))
        for t in range(d):
            p = s * d + t
            rels[0].add((s, 1 + p))
            rels[1].add((1 + p, d + p))
            rels[2].add((d + p, d * d + p))
            rels[3].add((d * d + p, d + p))
            rels[4].add((d + p, 1 + p))
            rels[5].add((1 + p, s))
    return rels


def part_hub():
    """The hexagon hub instance: the degree order takes every v first and
    lists the shared middle under each, while all hub hexagons form the one
    product V x middle."""
    ns, sizes = [], []
    print('Hexagon hub instance: degree-ordered size against a product', flush=True)
    ladder = (8, 16, 32, 64)
    for step, d in enumerate(ladder, 1):
        rels = hexagon_hub_instance(d)
        n = sum(len(rel) for rel in rels)
        w = max(dilworth_width(rel) for rel in rels)
        size, held, _min_sum = k_cycle_value(rels)
        want = cycle_count(rels)
        if held != want:
            raise AssertionError(f'hub d={d}: held {held} of {want} cycles')
        product = (d + 3 * d * d + 4) + 6 * d * d
        ns.append(n)
        sizes.append(size)
        print(f'[{step}/{len(ladder)} done] d {d:>3} w {w} N {n:>7} cycles {want:>9} '
              f'degree-ordered size {size:>9} size/N {size / n:7.2f} '
              f'product size {product:>7} product/N {product / n:.2f}', flush=True)
    print(f'  slope of degree-ordered size against N: {slope(ns, sizes):.2f}', flush=True)


def part_runs():
    """k = 5 and 6 over chains of runs: hubs of growing degree, fixed width."""
    rng = random.Random(41)
    cases = [(k, w, run) for k in (5, 6) for w in (1, 2, 4) for run in (1, 4, 16, 64)]
    print('Run chains: size against N w^e and against w times the edge sum', flush=True)
    for step, (k, w_arg, mean_run) in enumerate(cases, 1):
        e = math.ceil((k - 2) / 2)
        rels = [run_chains(rng, 2048, w_arg, mean_run) for _ in range(k)]
        n = sum(len(rel) for rel in rels)
        w = max(dilworth_width(rel) for rel in rels)
        size, held, min_sum = k_cycle_value(rels)
        want = cycle_count(rels)
        if held != want:
            raise AssertionError(f'k={k} run={mean_run} w={w}: held {held} of {want} cycles')
        print(f'[{step}/{len(cases)} done] k={k} w {w:>2} run {mean_run:>3} N {n:>7} '
              f'cycles {want:>16} size/(N w^{e}) {size / (n * w ** e):8.3f} '
              f'size/(w sum-min) {size / (w * min_sum):.3f}', flush=True)


def main():
    if sys.argv[1:] == ['runs']:
        part_runs()
        return
    if sys.argv[1:] == ['hub']:
        part_hub()
        return
    rng = random.Random(97)
    families = [
        ('band', lambda w, k: [band(2048, w) for _ in range(k)]),
        ('chains', lambda w, k: [chain_union(rng, 2048, w) for _ in range(k)]),
        ('uniform', lambda w, k: [uniform_random(rng, 64 * w, 2048 * w) for _ in range(k)]),
    ]
    ladder = (1, 2, 4, 8)
    total = 3 * len(families) * len(ladder)
    step = 0
    print('k-cycle shared values: size / (N w^e), e = ceil((k - 2) / 2)', flush=True)
    for k in (4, 5, 6):
        e = math.ceil((k - 2) / 2)
        for name, build in families:
            ws, ns, sizes = [], [], []
            for w_arg in ladder:
                rels = build(w_arg, k)
                n = sum(len(rel) for rel in rels)
                w = max(dilworth_width(rel) for rel in rels)
                size, held, min_sum = k_cycle_value(rels)
                want = cycle_count(rels)
                if held != want:
                    raise AssertionError(f'k={k} {name} w={w}: held {held} of {want} cycles')
                step += 1
                ws.append(w)
                ns.append(n)
                sizes.append(size)
                print(f'[{step}/{total} done] k={k} {name:<8} w {w:>4} N {n:>7} cycles {want:>11} '
                      f'size/(N w^{e}) {size / (n * w ** e):8.3f} size/N {size / n:9.2f} '
                      f'sum-min/(N w) {min_sum / (n * w):.3f}', flush=True)
            print(f'  k={k} {name}: exponent of size/N in w {fit(ws, ns, sizes):.2f} (law {e})', flush=True)


if __name__ == '__main__':
    main()
