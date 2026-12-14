"""Pair counts p and q against the square's factorized size.

A width-2 instance joins two structures over the same alphas: a beta hub
with a delta hub (cheap only grouped by (beta, delta)), and alpha blocks of
betas and deltas around one gamma per alpha (cheap only grouped by
(alpha, gamma)). The per-alpha-range program cannot separate them; a
partition by hub betas can. The lemma bound O(w (N + p)) is checked.
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import as_map, dilworth_width, slope  # noqa: E402
from multi_base_factorized import (  # noqa: E402
    adaptive_size, block_size, enumerate_cycles, groupings)


def cross_instance(big_l, s):
    r1, r2, r3, r0 = set(), set(), set(), set()
    for a in range(big_l):
        r1.add((a, 0))
        r0.add((0, a))
    for g in range(big_l):
        r2.add((0, g))
        r3.add((g, 0))
    base = big_l + 1
    for a in range(big_l):
        g = base + a
        for t in range(s):
            b = d = base + a * s + t
            r1.add((a, b))
            r0.add((d, a))
            r2.add((b, g))
            r3.add((g, d))
    return r1, r2, r3, r0


def main():
    print('Width-2 cross instance: pairs and factorized sizes.')
    ns, dp_sizes, hub_sizes = [], [], []
    for s in (4, 8, 16):
        big_l = s * s
        r1, r2, r3, r0 = cross_instance(big_l, s)
        n = sum(len(r) for r in (r1, r2, r3, r0))
        w = max(dilworth_width(r) for r in (r1, r2, r3, r0))
        r0a = collections.defaultdict(set)
        for d, a in r0:
            r0a[a].add(d)
        cycles = enumerate_cycles(r0a, as_map(r1), as_map(r2), as_map(r3))
        ag, bd = groupings(cycles)
        p, q = len(ag), len(bd)
        s_ag, s_bd = block_size(ag), block_size(bd)
        dp = adaptive_size(ag, bd)
        d1 = collections.Counter(b for _a, b in r1)
        d2 = collections.Counter(b for b, _g in r2)
        hubs = {b for b in d1 if d1[b] * d2[b] > 4 * (d1[b] + d2[b])}
        rest_ag, _rest_bd = groupings({c for c in cycles if c[1] not in hubs})
        _hub_ag, hub_bd = groupings({c for c in cycles if c[1] in hubs})
        hub = block_size(rest_ag) + block_size(hub_bd)
        bound = 2 * p + len(r1) + len(r0) + w * (2 * p + len(r2)) + w * (2 * p + len(r3))
        ns.append(n)
        dp_sizes.append(dp)
        hub_sizes.append(hub)
        print(f'  s={s:<3} L={big_l:<4} N {n:>6} w {w} cycles {len(cycles):>7} '
              f'p {p:>6} q {q:>6} | (alpha,gamma) {s_ag:>7} (beta,delta) {s_bd:>7} '
              f'alpha-range DP {dp:>7} hub partition {hub:>6} | lemma bound {bound:>8} '
              f'holds {s_ag <= bound}')
    print(f'  slope against N: alpha-range DP {slope(ns, dp_sizes):.2f}, '
          f'hub partition {slope(ns, hub_sizes):.2f}')


if __name__ == '__main__':
    main()
