"""A hub grid in which every meeting value fans out to w backward hubs, so
each meeting value has w backward predecessors at every alpha: the stress
for the meeting-edge sum, the R3 edges between an alpha's meeting values
and its backward two-step frontier. Measured against w^2 N and w^3 N for
the fat-thin, wedge and two-phase values, with cycles held checked against
closed walks.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import dilworth_width, slope  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value  # noqa: E402
from multi_base_hexagon_hybrid import hybrid_value  # noqa: E402
from multi_base_hexagon_wedge import wedge_value  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def fan_instance(w, groups=2):
    """Groups of M = w^2 alphas with two-value runs in w chains each way.
    Forward hub (c, c2, g) feeds block (c, g, c2) of D = 2w^2 values z; each
    z feeds backward hub (c, c3, g) for every c3, which reaches the
    backward runs of chain c of its group. Private hexagons lift the
    alphas above every hub."""
    m, run = w * w, 2
    p, d = groups * m, 2 * w * w
    hub_degree = max(m * run + d, w * d + m * run)
    private = (hub_degree - 2 * w * run) // 2 + 2
    off = 10 ** 8
    rels = [set() for _ in range(6)]

    def node(c, c2, g):
        return (c * w + c2) * groups + g

    for v in range(p):
        g = v // m
        for c in range(w):
            for k in range(run):
                x = (c * p + v) * run + k
                rels[0].add((v, x))
                rels[5].add((x, v))
                for c2 in range(w):
                    rels[1].add((x, node(c, c2, g)))
                    rels[4].add((node(c, c2, g), x))
        for t in range(private):
            y = off + v * private + t
            for i in range(1, 5):
                rels[i].add((y, y))
            rels[0].add((v, y))
            rels[5].add((y, v))
    for c in range(w):
        for g in range(groups):
            for c2 in range(w):
                for t in range(d):
                    z = ((c * groups + g) * w + c2) * d + t
                    rels[2].add((node(c, c2, g), z))
                    for c3 in range(w):
                        rels[3].add((z, node(c, c3, g)))
    return rels


def main():
    ladder = (2, 3, 4, 6)
    ns = []
    sizes = {'fat-thin': [], 'wedge': [], 'two-phase': []}
    print('Fan grid: hexagon values against w^2 N and w^3 N', flush=True)
    for step, w_arg in enumerate(ladder, 1):
        rels = fan_instance(w_arg)
        n = sum(len(rel) for rel in rels)
        w = max(dilworth_width(rel) for rel in rels)
        want = cycle_count(rels)
        got = {'fat-thin': fat_thin_value(rels), 'wedge': wedge_value(rels),
               'two-phase': hybrid_value(rels, 4 * w)}
        for name, (size, held) in got.items():
            if held != want:
                raise AssertionError(f'w={w_arg} {name}: held {held} of {want}')
            sizes[name].append(size)
        ns.append(n)
        print(f'[{step}/{len(ladder)} done] w {w_arg} (measured {w}) N {n:>7} hexagons {want:>11} | '
              + ' '.join(f'{k} {v[-1] / (w * w * n):6.3f} w^2N ({v[-1] / (w ** 3 * n):6.3f} w^3N)'
                         for k, v in sizes.items()), flush=True)
    for name, vals in sizes.items():
        print(f'  {name}: slope of size/N against w {slope(ladder, [s / n for s, n in zip(vals, ns)]):.2f}',
              flush=True)


if __name__ == '__main__':
    main()
