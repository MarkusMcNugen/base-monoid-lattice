"""The hexagon's value as a disjoint union over chain colorings. Each
relation is split into its chains; every choice of one chain per relation is
a width-1 instance, the instances partition the hexagons, and each is kept
by its own degree-ordered value. Checked: the cycles held against
closed-walk counts, every width-1 value against its own N (the width-1
lemma), and the total against w^5 N, beside the one hash-consed DAG.
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width  # noqa: E402
from multi_base_hexagon_nested import (  # noqa: E402
    combined_instance, hub_diagonal_instance, pair_explosion_instance)
from multi_base_hexagon_shared import hexagon_shared  # noqa: E402
from multi_base_k_cycle import hexagon_hub_instance, k_cycle_value  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def colored_value(rels):
    """Returns the total size over all colorings, the cycles held, the
    number of colorings, and the largest size / N of one coloring."""
    parts = [chain_partition(rel) for rel in rels]
    total, held, worst = 0, 0, 0.0
    families = 0
    for pick in itertools.product(*(range(len(p)) for p in parts)):
        sub = [parts[i][c] for i, c in enumerate(pick)]
        size, got, _min_sum = k_cycle_value(sub)
        families += 1
        total += size
        held += got
        if got:
            worst = max(worst, size / sum(len(r) for r in sub))
    return total, held, families, worst


def measure(step, count, label, rels):
    n = sum(len(rel) for rel in rels)
    w = max(dilworth_width(rel) for rel in rels)
    total, held, families, worst = colored_value(rels)
    shared, shared_held = hexagon_shared(rels)
    want = cycle_count(rels)
    if held != want or shared_held != want:
        raise AssertionError(f'{label}: held {held} and {shared_held} of {want} cycles')
    print(f'[{step}/{count} done] {label:<22} w {w} N {n:>6} cycles {want:>9} colorings {families:>4} '
          f'| colored size/N {total / n:7.2f} size/(w^5 N) {total / (n * w ** 5):7.3f} '
          f'worst width-1 size/N {worst:5.2f} | shared DAG size/N {shared / n:6.2f}', flush=True)


def main():
    rng = random.Random(31)
    cases = [('hub d=16', hexagon_hub_instance(16)),
             ('hub d=32', hexagon_hub_instance(32)),
             ('pair explosion d=16', pair_explosion_instance(16, 16)),
             ('hub with diagonal d=16', hub_diagonal_instance(16, 16)),
             ('combined d=16', combined_instance(16)),
             ('combined d=32', combined_instance(32)),
             ('band w=1', [band(256, 1) for _ in range(6)]),
             ('band w=2', [band(256, 2) for _ in range(6)]),
             ('band w=3', [band(256, 3) for _ in range(6)]),
             ('chains w=2', [chain_union(rng, 512, 2) for _ in range(6)]),
             ('chains w=3', [chain_union(rng, 512, 3) for _ in range(6)])]
    print('Hexagon value over chain colorings, against w^5 N and the shared DAG', flush=True)
    for step, (label, rels) in enumerate(cases, 1):
        measure(step, len(cases), label, rels)


if __name__ == '__main__':
    main()
