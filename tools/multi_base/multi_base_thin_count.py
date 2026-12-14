"""Cycles thin in both groupings, against N, on the adversarial instances.

A cycle is thin in a grouping when its block's product does not outweigh
its sides, |X||Y| < c(|X| + |Y|). Proof step (3) of the hub-partition lemma
needs the cycles thin in both groupings to number O(N).
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import as_map  # noqa: E402
from multi_base_factorized import enumerate_cycles, groupings  # noqa: E402
from multi_base_hub_padding import padded_cross  # noqa: E402
from multi_base_hub_hierarchy import alpha_gamma_hub_instance, overlap_instance  # noqa: E402
from multi_base_frontier import band, uniform_random  # noqa: E402
from multi_base_square_proof import ordered_rels  # noqa: E402
import random  # noqa: E402


def thin_both(rels, c=4):
    r1, r2, r3, r0 = rels
    r0a = collections.defaultdict(set)
    for d, a in r0:
        r0a[a].add(d)
    cycles = enumerate_cycles(r0a, as_map(r1), as_map(r2), as_map(r3))
    ag, bd = groupings(cycles)

    def thin(x, y):
        return len(x) * len(y) < c * (len(x) + len(y))
    count = sum(1 for (a, b, g, d) in cycles if thin(*ag[(a, g)]) and thin(*bd[(b, d)]))
    return sum(len(r) for r in rels), len(cycles), count


def main():
    cases = [('cross s=16', padded_cross(256, 16, 0)),
             ('padded cross s=16', padded_cross(256, 16, 16)),
             ('alpha-gamma hub m=128', alpha_gamma_hub_instance(128, 16)),
             ('overlap L=128', overlap_instance(128, 16)),
             ('band m=2048 w=4', [band(2048, 4) for _ in range(4)]),
             ('uniform m=362', [uniform_random(random.Random(7), 362, 32768) for _ in range(4)]),
             ('ordered runs n=131072', ordered_rels(131072, 'the two opposite pairs alternate'))]
    for label, rels in cases:
        n, total, thin = thin_both(rels)
        print(f'{label:<22} N {n:>6} cycles {total:>7} thin in both {thin:>5} per N {thin / n:.3f}')


if __name__ == '__main__':
    main()
