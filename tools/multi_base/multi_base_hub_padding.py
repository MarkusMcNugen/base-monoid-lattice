"""Hub classification by raw degrees against degrees on cycles.

The width-2 cross instance (an alpha-hub structure and a beta-hub structure
over the same alphas) is padded: every beta of the alpha structure gains
tuples in R1 and R2 that lie on no cycle, raising its raw degrees past the
hub threshold. The raw-degree partition then files those betas as hubs; the
partition by degrees counted only on cycle-carrying tuples does not.
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import as_map, dilworth_width, slope  # noqa: E402
from multi_base_factorized import (  # noqa: E402
    adaptive_size, block_size, enumerate_cycles, groupings)
from multi_base_pair_gap import cross_instance  # noqa: E402


def padded_cross(big_l, s, pad):
    r1, r2, r3, r0 = cross_instance(big_l, s)
    base = 10 * (big_l * s + big_l + 1)
    k = 0
    for a in range(big_l):
        for t in range(s):
            b = big_l + 1 + a * s + t
            for _ in range(pad):
                r1.add((base + k, b))
                k += 1
                r2.add((b, base + k))
                k += 1
    return r1, r2, r3, r0


def partition_size(cycles, hubs):
    rest, _ = groupings({c for c in cycles if c[1] not in hubs})
    _, hub = groupings({c for c in cycles if c[1] in hubs})
    return block_size(rest) + block_size(hub)


def hub_set(d1, d2):
    return {b for b in d1 if d1[b] * d2[b] > 4 * (d1[b] + d2[b])}


def main():
    print('Padded cross instance: hubs by raw degree against hubs by degree on cycles.')
    rows = collections.defaultdict(list)
    for s in (4, 8, 16):
        big_l = s * s
        r1, r2, r3, r0 = padded_cross(big_l, s, 16)
        n = sum(len(r) for r in (r1, r2, r3, r0))
        w = max(dilworth_width(r) for r in (r1, r2, r3, r0))
        r0a = collections.defaultdict(set)
        for d, a in r0:
            r0a[a].add(d)
        cycles = enumerate_cycles(r0a, as_map(r1), as_map(r2), as_map(r3))
        ag, bd = groupings(cycles)
        raw = hub_set(collections.Counter(b for _a, b in r1),
                      collections.Counter(b for b, _g in r2))
        on1 = collections.Counter(b for b in (c[1] for c in {(c[0], c[1]) for c in cycles}))
        on2 = collections.Counter(b for b in (c[0] for c in {(c[1], c[2]) for c in cycles}))
        part = hub_set(on1, on2)
        sizes = {'(alpha,gamma)': block_size(ag), '(beta,delta)': block_size(bd),
                 'alpha-range DP': adaptive_size(ag, bd),
                 'raw-degree hubs': partition_size(cycles, raw),
                 'on-cycle hubs': partition_size(cycles, part)}
        rows['N'].append(n)
        for key, val in sizes.items():
            rows[key].append(val)
        print(f'  s={s:<3} N {n:>6} w {w} cycles {len(cycles):>7} raw hubs {len(raw):>5} '
              f'on-cycle hubs {len(part)} | '
              + ' '.join(f'{k} {v:>7}' for k, v in sizes.items()))
    for key in ('(alpha,gamma)', '(beta,delta)', 'alpha-range DP', 'raw-degree hubs', 'on-cycle hubs'):
        print(f'  slope against N, {key}: {slope(rows["N"], rows[key]):.2f}')


if __name__ == '__main__':
    main()
