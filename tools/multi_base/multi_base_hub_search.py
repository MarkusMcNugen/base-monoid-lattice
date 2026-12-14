"""Search for width-2 squares that defeat the hub partition.

Each relation is the union of two monotone chains built from long runs
(horizontal and vertical segments of random length up to run_max), so hubs
of both kinds can share the same alphas. For each instance the factorized
size is taken four ways: grouped by (alpha, gamma), by (beta, delta), by the
per-alpha-range program, and by the beta-hub partition. A rule whose size
grows faster than N is defeated by the family.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import as_map, dilworth_width, slope  # noqa: E402
from multi_base_factorized import (  # noqa: E402
    adaptive_size, block_size, enumerate_cycles, groupings)


def run_chain(rng, m, run_max):
    rel, a, b = set(), 0, 0
    horizontal = rng.random() < 0.5
    while a < m and b < m:
        length = rng.randint(1, run_max)
        for _ in range(length):
            rel.add((a, b))
            if horizontal:
                b += 1
            else:
                a += 1
            if a >= m or b >= m:
                break
        horizontal = not horizontal
    return rel


def hub_partition_size(r1, r2, cycles):
    d1 = collections.Counter(b for _a, b in r1)
    d2 = collections.Counter(b for b, _g in r2)
    hubs = {b for b in d1 if d1[b] * d2[b] > 4 * (d1[b] + d2[b])}
    rest, _ = groupings({c for c in cycles if c[1] not in hubs})
    _, hub = groupings({c for c in cycles if c[1] in hubs})
    return block_size(rest) + block_size(hub)


def main():
    rng = random.Random(103)
    print('Width-2 squares from long-run chains: factorized size four ways.')
    rows = collections.defaultdict(list)
    for m in (256, 512, 1024, 2048):
        run_max = int(m ** 0.5)
        rels = [run_chain(rng, m, run_max) | run_chain(rng, m, run_max) for _ in range(4)]
        r1, r2, r3, r0 = rels
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        r0a = collections.defaultdict(set)
        for d, a in r0:
            r0a[a].add(d)
        cycles = enumerate_cycles(r0a, as_map(r1), as_map(r2), as_map(r3))
        ag, bd = groupings(cycles)
        sizes = {'(alpha,gamma)': block_size(ag), '(beta,delta)': block_size(bd),
                 'alpha-range DP': adaptive_size(ag, bd),
                 'beta-hub partition': hub_partition_size(r1, r2, cycles)}
        best = min(sizes.values())
        rows['N'].append(n)
        for k, v in sizes.items():
            rows[k].append(v)
        rows['best'].append(best)
        print(f'  m {m:>5} N {n:>6} w {w} cycles {len(cycles):>9} p {len(ag):>7} q {len(bd):>7} '
              + ' '.join(f'{k} {v:>8}' for k, v in sizes.items())
              + f' best/(N*w) {best / (n * w):.3f}')
    for k in ('(alpha,gamma)', '(beta,delta)', 'alpha-range DP', 'beta-hub partition', 'best'):
        print(f'  slope against N, {k}: {slope(rows["N"], rows[k]):.2f}')


if __name__ == '__main__':
    main()
