"""Counting hexagons at bounded width in near-linear time. Each relation is
split into its chains, and each width-1 coloring is counted in degree
order. A value whose run on one side has two or more values expands that
side's three-step frontier, which is the work the width-1 lemma bounds. A
side whose run is a single value x1 is answered per meeting value z by one
range count in a Fenwick tree of live values: at width 1 the middle values
between x1 and z are exactly the live values in the intersection of x1's
run and z's run. Work counts frontier edges and Fenwick steps; every count
is checked against closed walks.
"""
import bisect
import collections
import itertools
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width, slope  # noqa: E402
from multi_base_hexagon_nested import (  # noqa: E402
    combined_instance, hub_diagonal_instance, pair_explosion_instance)
from multi_base_k_cycle import hexagon_hub_instance  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


class Fenwick:
    def __init__(self, n):
        self.tree = [0] * (n + 1)
        self.steps = 0

    def add(self, i, delta):
        i += 1
        while i < len(self.tree):
            self.tree[i] += delta
            i += i & -i
            self.steps += 1

    def prefix(self, i):
        total = 0
        while i > 0:
            total += self.tree[i]
            i -= i & -i
            self.steps += 1
        return total


def count_width1(rels):
    """Hexagons of six single chains, and the work spent."""
    nxt = [collections.defaultdict(list) for _ in range(6)]
    prv = [collections.defaultdict(list) for _ in range(6)]
    for i, rel in enumerate(rels):
        for x, y in sorted(rel):
            nxt[i][x].append(y)
            prv[(i + 1) % 6][y].append(x)
    for table in nxt + prv:
        for key in table:
            table[key].sort()
    values = [sorted(set(nxt[j]) | set(prv[j])) for j in range(6)]
    index = [{v: k for k, v in enumerate(vals)} for vals in values]
    trees = [Fenwick(len(vals)) for vals in values]
    middle = [set(nxt[j]) & set(prv[j]) for j in range(6)]
    for j in range(6):
        for v in middle[j]:
            trees[j].add(index[j][v], 1)
    deg = {(j, x): len(nxt[j][x]) + len(prv[j][x]) for j in range(6) for x in values[j]}
    dead = set()
    total, work = 0, 0

    def expand(adj, i, x, sign):
        nonlocal work
        level = {x: 1}
        dom = i
        for _ in range(3):
            nxt_dom = (dom + sign) % 6
            grown = collections.defaultdict(int)
            for u, paths in level.items():
                outs = adj[dom].get(u, ())
                work += len(outs)
                for y in outs:
                    if (nxt_dom, y) not in dead:
                        grown[y] += paths
            level = grown
            dom = nxt_dom
        return level

    def live_between(dom, run_a, run_b):
        """Live middle values of domain dom inside both runs."""
        lo, hi = max(run_a[0], run_b[0]), min(run_a[-1], run_b[-1])
        if lo > hi:
            return 0
        vals = values[dom]
        a, b = bisect.bisect_left(vals, lo), bisect.bisect_right(vals, hi)
        tree = trees[dom]
        return tree.prefix(b) - tree.prefix(a)

    for v in sorted(deg, key=lambda key: -deg[key]):
        i, x = v
        fwd_run, bwd_run = nxt[i].get(x, []), prv[i].get(x, [])
        expand_f = len(fwd_run) >= 2 or len(bwd_run) < 2
        expand_b = len(bwd_run) >= 2 or len(fwd_run) < 2
        fwd = expand(nxt, i, x, 1) if expand_f else None
        bwd = expand(prv, i, x, -1) if expand_b else None
        if fwd is not None and bwd is not None:
            total += sum(paths * bwd[z] for z, paths in fwd.items() if z in bwd)
        elif bwd is not None and fwd_run and ((i + 1) % 6, fwd_run[0]) not in dead:
            x1 = fwd_run[0]
            run1 = nxt[(i + 1) % 6].get(x1, [])
            if run1:
                for z, paths in bwd.items():
                    pre = prv[(i + 3) % 6].get(z, [])
                    if pre:
                        total += paths * live_between((i + 2) % 6, run1, pre)
        elif fwd is not None and bwd_run and ((i + 5) % 6, bwd_run[0]) not in dead:
            x5 = bwd_run[0]
            run5 = prv[(i + 5) % 6].get(x5, [])
            if run5:
                for z, paths in fwd.items():
                    post = nxt[(i + 3) % 6].get(z, [])
                    if post:
                        total += paths * live_between((i + 4) % 6, post, run5)
        dead.add(v)
        if x in middle[i]:
            trees[i].add(index[i][x], -1)
    return total, work + sum(t.steps for t in trees)


def count_hexagons(rels):
    """Total over all width-1 colorings: hexagons, work, colorings, and the
    largest work / (N_c log2 N_c) of one coloring."""
    parts = [chain_partition(rel) for rel in rels]
    total, work, families, worst = 0, 0, 0, 0.0
    for pick in itertools.product(*(range(len(p)) for p in parts)):
        sub = [parts[i][c] for i, c in enumerate(pick)]
        got, spent = count_width1(sub)
        n_c = sum(len(r) for r in sub)
        families += 1
        total += got
        work += spent
        worst = max(worst, spent / (n_c * math.log2(max(n_c, 2))))
    return total, work, families, worst


def measure(step, count, label, rels):
    n = sum(len(rel) for rel in rels)
    w = max(dilworth_width(rel) for rel in rels)
    total, work, families, worst = count_hexagons(rels)
    want = cycle_count(rels)
    if total != want:
        raise AssertionError(f'{label}: counted {total} of {want} hexagons')
    unit = n * math.log2(n)
    print(f'[{step}/{count} done] {label:<22} w {w} N {n:>6} hexagons {want:>10} colorings {families:>4} '
          f'| work/(N log N) {work / unit:7.3f} work/(w^5 N log N) {work / (w ** 5 * unit):6.3f} '
          f'worst coloring {worst:5.3f}', flush=True)
    return n, work


def main():
    rng = random.Random(37)
    cases = [('hub d=32', hexagon_hub_instance(32)),
             ('pair explosion d=32', pair_explosion_instance(32, 32)),
             ('hub with diagonal d=32', hub_diagonal_instance(32, 32)),
             ('combined d=32', combined_instance(32)),
             ('band w=1', [band(1024, 1) for _ in range(6)]),
             ('band w=2', [band(1024, 2) for _ in range(6)]),
             ('band w=3', [band(512, 3) for _ in range(6)]),
             ('chains w=2', [chain_union(rng, 1024, 2) for _ in range(6)]),
             ('chains w=3', [chain_union(rng, 512, 3) for _ in range(6)])]
    scale = [(m, [band(m, 2) for _ in range(6)]) for m in (256, 512, 1024, 2048)]
    total = len(cases) + len(scale)
    print('Hexagon counts over width-1 colorings: work against N log N', flush=True)
    for step, (label, rels) in enumerate(cases, 1):
        measure(step, total, label, rels)
    ns, works = [], []
    for k, (m, rels) in enumerate(scale, len(cases) + 1):
        n, work = measure(k, total, f'band w=2 m={m}', rels)
        ns.append(n)
        works.append(work)
    print(f'  bands w=2: slope of work against N {slope(ns, works):.2f}', flush=True)


if __name__ == '__main__':
    main()
