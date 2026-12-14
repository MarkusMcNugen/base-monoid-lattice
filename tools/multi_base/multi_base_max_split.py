"""The max-split value for k-cycles, measured against N w^e with
e = ceil((k - 2) / 2). Relation i joins domain i to domain i + 1 (mod k).

Values are ranked by non-increasing degree. A path is low when every value
strictly inside it ranks below both of its ends. The low paths from s to t
of length l form one node: the disjoint union, over the highest inside
value r and its place, of the product of the low paths from s to r and
from r to t. A cycle is the low closed path through its highest value,
split at its second highest. Every node is static and shared by its two
ends. Eliminating the values from the lowest up, each value r joins every
low path into it with every low path out of it.

The size counts the tuples, the nodes and three per split (the product and
its two factor edges). The cycles held are checked against closed-walk
counts, and the degree-ordered fan value of multi_base_k_cycle.py, which
meets its halves at depth floor(k / 2), is printed beside it.
"""
import collections
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, degree_order, dilworth_width  # noqa: E402
from multi_base_k_cycle import hexagon_hub_instance, k_cycle_value, run_chains  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def max_split_value(rels):
    """Returns (size, nodes, splits, held) of the max-split value."""
    k = len(rels)
    deg = collections.Counter()
    for i, rel in enumerate(rels):
        for x, y in rel:
            deg[(i, x)] += 1
            deg[((i + 1) % k, y)] += 1
    order = degree_order(deg)
    rank = {v: n for n, v in enumerate(order)}
    into = collections.defaultdict(lambda: collections.defaultdict(set))
    out = collections.defaultdict(lambda: collections.defaultdict(set))
    count = {}
    for i, rel in enumerate(rels):
        for x, y in rel:
            a, b = (i, x), ((i + 1) % k, y)
            count[(a, b, 1)] = 1
            if rank[a] < rank[b]:
                into[b][1].add(a)
            else:
                out[a][1].add(b)
    nodes = splits = held = 0
    for r in reversed(order):
        ins = into.pop(r, {})
        outs = out.pop(r, {})
        for j1, srcs in ins.items():
            for j2, dsts in outs.items():
                length = j1 + j2
                if length > k:
                    continue
                for s in srcs:
                    cs = count[(s, r, j1)]
                    for t in dsts:
                        if length == k and s != t:
                            continue
                        key = (s, t, length)
                        if key not in count:
                            count[key] = 0
                            nodes += 1
                            if length < k:
                                if rank[s] < rank[t]:
                                    into[t][length].add(s)
                                else:
                                    out[s][length].add(t)
                        paths = cs * count[(r, t, j2)]
                        count[key] += paths
                        splits += 1
                        if length == k:
                            held += paths
    n = sum(len(rel) for rel in rels)
    roots = sum(1 for key in count if key[2] == k)
    size = n + nodes + 3 * splits + roots + 1
    return size, nodes, splits, held


def meet_killer(L):
    """k = 8, every relation but the last one chain. Takers v_i (domain 0),
    raised above everything by padding, run to b_i and b_(i+1); all b meet at
    the pinch m, which runs to y_0 .. y_(L-1); each y runs to 2L - 1 values z;
    the z close in groups of 2L at a_g, every a_g meets at c, and c runs to
    e_i, which returns to v_i. Every taker meets all ~2L^2 values z at depth 4,
    so the fan value keeps ~2L^3 meeting pairs against N ~ 6L^2."""
    D = 2 * L
    pad = 2 * L
    rels = [set() for _ in range(8)]
    for i in range(L):
        rels[0].add((i, i))
        rels[0].add((i, i + 1))
        rels[6].add((0, i))
        rels[7].add((i, i))
        for t in range(pad):
            rels[7].add((L + i * pad + t, i))
    for j in range(L + 1):
        rels[1].add((j, 0))
    zs = 0
    for y in range(L):
        rels[2].add((0, y))
        for t in range(D - 1):
            rels[3].add((y, zs))
            zs += 1
    for z in range(zs):
        rels[4].add((z, z // (2 * L)))
    for g in range((zs + 2 * L - 1) // (2 * L)):
        rels[5].add((g, 0))
    return rels


def row(label, rels, fan=True):
    k = len(rels)
    e = math.ceil((k - 2) / 2)
    n = sum(len(rel) for rel in rels)
    w = max(dilworth_width(rel) for rel in rels)
    size, nodes, splits, held = max_split_value(rels)
    want = cycle_count(rels)
    if held != want:
        raise AssertionError(f'{label}: held {held} of {want} cycles')
    text = (f'{label:<28} k={k} w {w:>2} N {n:>7} cycles {want:>14} '
            f'max-split/N {size / n:7.2f} /(N w^{e}) {size / (n * w ** e):7.3f}')
    if fan:
        fan_size, fan_held, _ = k_cycle_value(rels)
        if fan_held != want:
            raise AssertionError(f'{label}: fan held {fan_held} of {want} cycles')
        text += f'   fan/N {fan_size / n:8.2f}'
    print(text, flush=True)
    return n, size


def main():
    part = sys.argv[1] if len(sys.argv) > 1 else 'all'
    rng = random.Random(53)
    if part in ('band', 'all'):
        print('Bands of width w (each value joined to the 2w - 1 nearest)', flush=True)
        for k in (4, 6, 8, 10):
            for w in (1, 2, 4, 8):
                row(f'band m=256 w={w}', [band(256, w) for _ in range(k)], fan=k <= 8)
    if part in ('chains', 'all'):
        print('Random chain unions', flush=True)
        for k in (6, 8, 10):
            for w in (1, 2, 4, 8):
                row(f'chains m=1024 w={w}', [chain_union(rng, 1024, w) for _ in range(k)],
                    fan=k <= 8)
    if part in ('runs', 'all'):
        print('Run chains (runs of mean length r: hubs at run ends)', flush=True)
        for k in (6, 8):
            for w in (1, 2, 4):
                for run in (4, 16, 64):
                    row(f'runs m=1024 w={w} r={run}',
                        [run_chains(rng, 1024, w, run) for _ in range(k)])
    if part in ('hub', 'all'):
        print('Hexagon hub instance (degree order meets N^1.5 at width 2)', flush=True)
        for d in (8, 16, 32):
            row(f'hub d={d}', hexagon_hub_instance(d))
    if part in ('meet', 'all'):
        print('k = 8 family whose depth-4 meeting pairs grow as N^1.5', flush=True)
        for L in (8, 16, 32, 64):
            row(f'meet-killer L={L}', meet_killer(L))


if __name__ == '__main__':
    main()
