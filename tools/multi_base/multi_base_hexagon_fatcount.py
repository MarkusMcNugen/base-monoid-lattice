"""Counting hexagons with fat and thin tuples in near-linear time, one degree
order, no coloring. Piece 1 expands v's fat forward tuples three steps; the
backward side goes two steps, its counts go into one Fenwick tree per chain
of the relation into the meeting domain, and each meeting value z reads its
run in each chain as one range sum. A tuple killed at an already processed
x4 is left out by a flag at insertion, and a processed z keeps at most one
live tuple per chain, read directly. Piece 2 is the mirror. The all-thin
remainder is counted by the plain degree order. Work counts frontier edges
and Fenwick steps; the meeting values, remainder included, and the
candidates read by range sums are summed against w N.
"""
import collections
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width  # noqa: E402
from multi_base_hexagon_count import Fenwick  # noqa: E402
from multi_base_hexagon_nested import (  # noqa: E402
    combined_instance, hub_diagonal_instance, pair_explosion_instance)
from multi_base_k_cycle import hexagon_hub_instance  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


class Chains:
    """Chains of the six relations with their runs and one Fenwick tree per
    chain over its head values and over its tail values."""

    def __init__(self, rels):
        self.chain_of = [{} for _ in range(6)]
        self.out_run = [collections.defaultdict(list) for _ in range(6)]
        self.in_run = [collections.defaultdict(list) for _ in range(6)]
        self.width = []
        for i, rel in enumerate(rels):
            parts = chain_partition(rel)
            self.width.append(len(parts))
            for c, chain in enumerate(parts):
                for x, y in chain:
                    self.chain_of[i][(x, y)] = c
                    self.out_run[i][(x, c)].append(y)
                    self.in_run[i][(y, c)].append(x)
        for table in self.out_run + self.in_run:
            for key in table:
                table[key].sort()
        self.heads, self.tails = [], []
        for i in range(6):
            heads = collections.defaultdict(set)
            tails = collections.defaultdict(set)
            for (y, c) in self.in_run[i]:
                heads[c].add(y)
            for (x, c) in self.out_run[i]:
                tails[c].add(x)
            self.heads.append({c: Index(sorted(vals)) for c, vals in heads.items()})
            self.tails.append({c: Index(sorted(vals)) for c, vals in tails.items()})
        self.head_chains = [collections.defaultdict(list) for _ in range(6)]
        self.tail_chains = [collections.defaultdict(list) for _ in range(6)]
        for i in range(6):
            for (y, c) in self.in_run[i]:
                self.head_chains[i][y].append(c)
            for (x, c) in self.out_run[i]:
                self.tail_chains[i][x].append(c)


class Index:
    """Sorted values of one chain with a Fenwick tree over them."""

    def __init__(self, vals):
        self.vals = vals
        self.pos = {v: k for k, v in enumerate(vals)}
        self.tree = Fenwick(len(vals))

    def range_sum(self, lo, hi):
        import bisect
        a = bisect.bisect_left(self.vals, lo)
        b = bisect.bisect_right(self.vals, hi)
        return self.tree.prefix(b) - self.tree.prefix(a)


def fat_thin_count(rels):
    """Returns hexagons, work, and the sum of meeting-set sizes."""
    ch = Chains(rels)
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
    processed = set()
    total, work, meet_sum, candidates = 0, 0, 0, 0

    def walk(adj, i, start, sign, steps):
        nonlocal work
        level = collections.Counter({y: 1 for y in start})
        dom = (i + sign) % 6
        for _ in range(steps - 1):
            grown = collections.Counter()
            for u, paths in level.items():
                outs = adj[dom].get(u, ())
                work += len(outs)
                for y in outs:
                    grown[y] += paths
            level = grown
            dom = (dom + sign) % 6
        return level

    def far_counts(rel_i, near, far_dom, meet, out_side):
        """For each z in meet, the number of paths z -> near (out_side) or
        near -> z, through live tuples of relation rel_i, weighted by the
        counts in near; via range sums per chain."""
        nonlocal work
        index = ch.heads[rel_i] if out_side else ch.tails[rel_i]
        chains_of = ch.head_chains[rel_i] if out_side else ch.tail_chains[rel_i]
        runs = ch.in_run[rel_i] if out_side else ch.out_run[rel_i]
        inserted = []
        for u, cnt in near.items():
            for c in chains_of.get(u, ()):
                if (far_dom, u) in processed and len(runs[(u, c)]) >= 2:
                    continue
                idx = index[c]
                idx.tree.add(idx.pos[u], cnt)
                inserted.append((idx, idx.pos[u], cnt))
        result = {}
        z_dom = (far_dom - 1) % 6 if out_side else (far_dom + 1) % 6
        other_runs = ch.out_run[rel_i] if out_side else ch.in_run[rel_i]
        other_chains = ch.tail_chains[rel_i] if out_side else ch.head_chains[rel_i]
        for z in meet:
            if (z_dom, z) in processed:
                live = nxt[rel_i].get(z, ()) if out_side else prv[(rel_i + 1) % 6].get(z, ())
                work += len(live)
                got = sum(near.get(u, 0) for u in live)
            else:
                got = 0
                for c in other_chains.get(z, ()):
                    run = other_runs[(z, c)]
                    got += index[c].range_sum(run[0], run[-1]) if c in index else 0
            if got:
                result[z] = got
        for idx, p, cnt in inserted:
            idx.tree.add(p, -cnt)
        work += sum(idx.tree.steps for idx in index.values())
        for idx in index.values():
            idx.tree.steps = 0
        return result

    for v in sorted(deg, key=lambda key: -deg[key]):
        i, x = v
        back = (i - 1) % 6
        fwd_all = set(nxt[i].get(x, ()))
        bwd_all = set(prv[i].get(x, ()))
        fwd_fat = {y for y in fwd_all if len(ch.out_run[i][(x, ch.chain_of[i][(x, y)])]) >= 2}
        bwd_fat = {u for u in bwd_all if len(ch.in_run[back][(x, ch.chain_of[back][(u, x)])]) >= 2}
        if fwd_fat and bwd_all:
            f3 = walk(nxt, i, fwd_fat, 1, 3)
            b2 = walk(prv, i, bwd_all, -1, 2)
            pb = far_counts((i + 3) % 6, b2, (i + 4) % 6, list(f3), True)
            meet_sum += len(pb)
            candidates += len(f3)
            total += sum(f3[z] * cnt for z, cnt in pb.items())
        fwd_thin = fwd_all - fwd_fat
        if fwd_thin and bwd_fat:
            b3 = walk(prv, i, bwd_fat, -1, 3)
            f2 = walk(nxt, i, fwd_thin, 1, 2)
            pf = far_counts((i + 2) % 6, f2, (i + 2) % 6, list(b3), False)
            meet_sum += len(pf)
            candidates += len(b3)
            total += sum(b3[z] * cnt for z, cnt in pf.items())
        processed.add(v)
        for y in fwd_fat:
            nxt[i][x].discard(y)
            prv[(i + 1) % 6][y].discard(x)
        for u in bwd_fat:
            prv[i][x].discard(u)
            nxt[back][u].discard(x)
    rest_total, rest_work, rest_met = remainder_count(nxt, prv)
    return total + rest_total, work + rest_work, meet_sum + rest_met, candidates


def remainder_count(nxt, prv):
    """Hexagons of the all-thin remainder by the plain degree order."""
    deg = {}
    for i in range(6):
        for x in set(nxt[i]) | set(prv[i]):
            deg[(i, x)] = len(nxt[i].get(x, ())) + len(prv[i].get(x, ()))
    dead = set()
    total, work, met = 0, 0, 0
    for v in sorted(deg, key=lambda key: -deg[key]):
        i, x = v
        ends = []
        for adj, sign in ((nxt, 1), (prv, -1)):
            level = {x: 1}
            dom = i
            for _ in range(3):
                nxt_dom = (dom + sign) % 6
                grown = collections.Counter()
                for u, paths in level.items():
                    outs = adj[dom].get(u, ())
                    work += len(outs)
                    for y in outs:
                        if (nxt_dom, y) not in dead:
                            grown[y] += paths
                level = grown
                dom = nxt_dom
            ends.append(level)
        meet = [z for z in ends[0] if z in ends[1]]
        total += sum(ends[0][z] * ends[1][z] for z in meet)
        met += len(meet)
        dead.add(v)
    return total, work, met


def main():
    rng = random.Random(47)
    cases = [('hub d=32', hexagon_hub_instance(32)),
             ('pair explosion d=32', pair_explosion_instance(32, 32)),
             ('hub with diagonal d=32', hub_diagonal_instance(32, 32)),
             ('combined d=32', combined_instance(32)),
             ('band w=1 m=1024', [band(1024, 1) for _ in range(6)]),
             ('band w=2 m=1024', [band(1024, 2) for _ in range(6)]),
             ('band w=4 m=1024', [band(1024, 4) for _ in range(6)]),
             ('band w=8 m=512', [band(512, 8) for _ in range(6)]),
             ('chains w=2', [chain_union(rng, 1024, 2) for _ in range(6)]),
             ('chains w=4', [chain_union(rng, 1024, 4) for _ in range(6)]),
             ('chains w=8', [chain_union(rng, 512, 8) for _ in range(6)]),
             ('band w=4 m=256', [band(256, 4) for _ in range(6)]),
             ('band w=4 m=2048', [band(2048, 4) for _ in range(6)])]
    print('Fat-thin hexagon counts: work against w^3 N log N, meeting values against w N', flush=True)
    for step, (label, rels) in enumerate(cases, 1):
        n = sum(len(rel) for rel in rels)
        w = max(dilworth_width(rel) for rel in rels)
        total, work, meet, cand = fat_thin_count(rels)
        want = cycle_count(rels)
        if total != want:
            raise AssertionError(f'{label}: counted {total} of {want} hexagons')
        unit = n * math.log2(n)
        print(f'[{step}/{len(cases)} done] {label:<22} w {w} N {n:>6} hexagons {want:>11} '
              f'| work/(N log N) {work / unit:7.3f} work/(w^3 N log N) {work / (w ** 3 * unit):6.3f} '
              f'| meeting/(w N) {meet / (w * n):6.3f} candidates/(w N) {cand / (w * n):6.3f}',
              flush=True)


if __name__ == '__main__':
    main()
